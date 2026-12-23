/-
Exact sequences of torus bundles over products of moduli spaces of stable curves.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Scalars
import Canon.Lemmas.GromovWitten.FixedMaps.BundleMetric
import Canon.Lemmas.GromovWitten.FixedMaps.FibreUniqueness
import Canon.Lemmas.GromovWitten.FixedMaps.FoldedSequence
import Canon.Lemmas.GromovWitten.FixedMaps.NaturalSum

/-!
# Exact sequences of torus bundles

Let natural representations of a torus on the fixed stable maps with a numbered graph form an exact
sequence, and let them be the fibres of torus bundles.  Then the product of the equivariant Euler
classes of the even terms is that of the odd terms.  The same is true for the parts with the weights
in a given set, such as the moving parts and the fixed parts.

## Main definitions

* `GromovWitten.FixedMaps.TorusBundle.IsHom`, `GromovWitten.FixedMaps.NaturalRepresentation.IsHom`:
  homomorphisms.

## Main results

* `GromovWitten.FixedMaps.TorusBundle.exists_isIso_of_exact`: folded exact sequences.
* `GromovWitten.FixedMaps.TorusBundle.HasFibres.eulerClass_eq_of_exact`: their Euler classes.
* `GromovWitten.FixedMaps.TorusBundle.HasFibres.eulerClass_mul_eq_mul`: exact sequences with five
  terms.
-/

open Filter Finset Function StableMappingClass.Moduli Topology
open GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

namespace TorusBundle

variable {V : Type} {g n : V → ℕ} {B B' : TorusBundle g n} {C : ∀ v, StableNodalCurve (g v) (n v)}
  {D : ℕ → ∀ v, StableNodalCurve (g v) (n v)} {h : ∀ v k, (C v).carrier → (D k v).carrier}

/-- Linear maps `f C` of the fibres are a **homomorphism of torus bundles**: they respect the torus,
the isomorphisms of the curves and converging vectors. -/
structure IsHom (f : ∀ C, B.fibre C →ₗ[ℂ] B'.fibre C) : Prop where
  torusAction : ∀ C x, f C (B.torusAction C x) = B'.torusAction C (f C x)
  map : ∀ {C C'} (e : ∀ v, RiemannSurface.Biholomorph (C v).carrier (C' v).carrier)
    (he : ∀ v, IsNodalIso (C v) (C' v) (e v)) x, f C' (B.map e he x) = B'.map e he (f C x)
  tendsToVector : ∀ {C} {D : ℕ → ∀ v, StableNodalCurve (g v) (n v)}
    {h : ∀ v k, (C v).carrier → (D k v).carrier},
    (∀ v, IsNearLimit (C v) (fun k => D k v) (h v)) → ∀ {x x₀}, B.TendsToVector h x x₀ →
      B'.TendsToVector h (fun k => f (D k) (x k)) (f C x₀)

/-- The values of the isomorphism of a folded exact sequence at converging vectors converge. -/
theorem IsHom.tendsToVector_of_orthogonal {f : ∀ C, B.fibre C →ₗ[ℂ] B'.fibre C}
    {f' : ∀ C, B'.fibre C →ₗ[ℂ] B.fibre C} (hf : IsHom f) (hf' : IsHom f')
    {s : ∀ C, B.fibre C →ₗ⋆[ℂ] B.fibre C →ₗ[ℂ] ℂ} (hs : B.IsMetric s)
    {s' : ∀ C, B'.fibre C →ₗ⋆[ℂ] B'.fibre C →ₗ[ℂ] ℂ} (hs' : B'.IsMetric s')
    {δ : ∀ C, B.fibre C ≃ₗ[ℂ] B'.fibre C} (hδ : ∀ C x y, δ C x = y ↔
      (∀ a, s' C (f C a) (y - f C x) = 0) ∧ ∀ b, s C (f' C b) (x - f' C y) = 0)
    (H : ∀ v, IsNearLimit (C v) (fun k => D k v) (h v)) {x : ∀ k, B.fibre (D k)} {x₀ : B.fibre C}
    (hx : B.TendsToVector h x x₀) : B'.TendsToVector h (fun k => δ (D k) (x k)) (δ C x₀) := by
  refine tendsToVector_of_smul H fun φ hφ c c₀ y hc hy => ?_
  have hk (k) := (hδ _ _ _).1 (map_smul (δ (D (φ k))) (c k) (x (φ k)))
  have hx' := (hx.comp hφ).smul hc
  rw [← map_smul]
  refine ((hδ C _ _).2 ⟨fun a => ?_, fun b => ?_⟩).symm
  · obtain ⟨ψ, hψ, a', ha⟩ := exists_subseq_tendsToVector (fun v => (H v).comp hφ) a
    have H' (v) := ((H v).comp hφ).comp hψ
    have h1 := hs'.tendsto H' (hf.tendsToVector H' ha)
      ((hy.comp hψ).sub (hf.tendsToVector H' (hx'.comp hψ)))
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => ((hk (ψ k)).1 _).symm)
  · obtain ⟨ψ, hψ, b', hb⟩ := exists_subseq_tendsToVector (fun v => (H v).comp hφ) b
    have H' (v) := ((H v).comp hφ).comp hψ
    have h1 := hs.tendsto H' (hf'.tendsToVector H' hb)
      ((hx'.comp hψ).sub (hf'.tendsToVector H' (hy.comp hψ)))
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => ((hk (ψ k)).2 _).symm)

/-- The complement of the range of a homomorphism is invariant under the torus. -/
theorem IsHom.apply_torusAction_eq_zero {f : ∀ C, B.fibre C →ₗ[ℂ] B'.fibre C} (hf : IsHom f)
    {s : ∀ C, B'.fibre C →ₗ⋆[ℂ] B'.fibre C →ₗ[ℂ] ℂ} (hs : B'.IsMetric s) {y : B'.fibre C}
    (hy : ∀ a, s C (f C a) y = 0) (a : B.fibre C) : s C (f C a) (B'.torusAction C y) = 0 := by
  classical
  rw [← univ_sum_single a, map_sum, map_sum, LinearMap.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  have h1 : B.torusAction C (Pi.single i (a i)) = B.weight i • Pi.single i (a i) := by
    refine funext fun j => ?_
    change B.weight j • (Pi.single i (a i) : B.fibre C) j =
      B.weight i • (Pi.single i (a i) : B.fibre C) j
    obtain rfl | hj := eq_or_ne j i
    · rfl
    · rw [Pi.single_eq_of_ne hj, smul_zero, smul_zero]
  rw [hs.torusAction C (B.weight i) _ _ (by rw [← hf.torusAction, h1, map_smul]), hy, mul_zero]

/-- **A folded exact sequence of torus bundles** gives an isomorphism. -/
theorem exists_isIso_of_exact {f : ∀ C, B.fibre C →ₗ[ℂ] B'.fibre C}
    {f' : ∀ C, B'.fibre C →ₗ[ℂ] B.fibre C} (hf : IsHom f) (hf' : IsHom f')
    (h : ∀ C, Exact (f C) (f' C)) (h' : ∀ C, Exact (f' C) (f C)) :
    ∃ δ : ∀ C, B.fibre C ≃ₗ[ℂ] B'.fibre C, IsIso δ := by
  obtain ⟨s, hs⟩ := B.exists_isMetric
  obtain ⟨s', hs'⟩ := B'.exists_isMetric
  have hfin (B : TorusBundle g n) (C) : FiniteDimensional ℂ (B.fibre C) := by
    choose φ _ using fun i => (B.bundle i).exists_frame (C (B.vertex i))
    exact (LinearEquiv.piCongrRight φ).symm.finiteDimensional
  choose δ hδ using fun C => exists_equiv_of_exact (hs.pos C) (hs'.pos C) (h C) (h' C)
  have hδ' (C x) := (hδ C x (δ C x)).1 rfl
  have hδs (C y x) : (δ C).symm y = x ↔
      (∀ b, s C (f' C b) (x - f' C y) = 0) ∧ ∀ a, s' C (f C a) (y - f C x) = 0 :=
    (LinearEquiv.symm_apply_eq _).trans (eq_comm.trans ((hδ C x y).trans and_comm))
  refine ⟨δ, ⟨fun C x => (hδ C _ _).2 ⟨fun a => ?_, fun b => ?_⟩,
    fun {C C'} e he x => (hδ C' _ _).2 ⟨fun a => ?_, fun b => ?_⟩, fun {C D h} H x x₀ =>
      ⟨fun hx => ?_, hf.tendsToVector_of_orthogonal hf' hs hs' hδ H⟩⟩⟩
  · rw [hf.torusAction, ← map_sub]
    exact hf.apply_torusAction_eq_zero hs' (hδ' C x).1 a
  · rw [hf'.torusAction, ← map_sub]
    exact hf'.apply_torusAction_eq_zero hs (hδ' C x).2 b
  · obtain ⟨a, rfl⟩ := (B.map e he).surjective a
    rw [hf.map, hf.map, ← map_sub, hs'.map]
    exact (hδ' C x).1 a
  · obtain ⟨b, rfl⟩ := (B'.map e he).surjective b
    rw [hf'.map, hf'.map, ← map_sub, hs.map]
    exact (hδ' C x).2 b
  · simpa using hf'.tendsToVector_of_orthogonal hf hs' hs hδs H hx

/-- The part of a direct sum with the weights in a set `p`. -/
theorem eulerClass_restrict_pi (hg : ∀ v, 2 < 2 * g v + n v) {κ : Type} [Fintype κ]
    (B : κ → TorusBundle g n) (p : ℂ → Prop) :
    ((pi B).restrict fun i => p ((pi B).weight i)).eulerClass hg =
      ∏ k, ((B k).restrict fun i => p ((B k).weight i)).eulerClass hg := by
  simp only [eulerClass_restrict]
  exact Fintype.prod_sigma _

theorem eulerClass_restrict_sum (hg : ∀ v, 2 < 2 * g v + n v) (B B' : TorusBundle g n)
    (p : ℂ → Prop) : ((B.sum B').restrict fun i => p ((B.sum B').weight i)).eulerClass hg =
      (B.restrict fun i => p (B.weight i)).eulerClass hg *
        (B'.restrict fun i => p (B'.weight i)).eulerClass hg := by
  refine (eulerClass_restrict_pi hg _ p).trans ?_
  rw [Fintype.prod_bool, mul_comm]
  rfl

/-- The parts of isomorphic torus bundles with the weights in a set `p` have the same equivariant
Euler class. -/
theorem IsIso.eulerClass_restrict_eq [Fintype V] {δ : ∀ C, B.fibre C ≃ₗ[ℂ] B'.fibre C}
    (hδ : IsIso δ) (hg : ∀ v, 2 < 2 * g v + n v) (p : ℂ → Prop) :
    (B.restrict fun i => p (B.weight i)).eulerClass hg =
      (B'.restrict fun i => p (B'.weight i)).eulerClass hg := by
  classical
  have key {B : TorusBundle g n} {S : Finset ℂ} (hS : ∀ i, B.weight i ∈ S) :
      (B.restrict fun i => p (B.weight i)).eulerClass hg =
        ∏ w ∈ S with p w, (B.restrict fun i => B.weight i = w).eulerClass hg := by
    simp only [eulerClass_restrict]
    refine Eq.trans (prod_congr rfl fun i _ => ?_) Finset.prod_comm
    rw [prod_ite_eq]
    simp [hS]
  rw [key (S := univ.image B.weight ∪ univ.image B'.weight) (by simp),
    key (S := univ.image B.weight ∪ univ.image B'.weight) (by simp)]
  refine prod_congr rfl fun w _ => ?_
  obtain ⟨δ', hδ'⟩ := hδ.exists_restrict w
  exact hδ'.eulerClass_eq hg

end TorusBundle

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

/-- Linear maps of the spaces of two natural representations are a **homomorphism**: they respect
the torus, the isomorphisms of the stable maps and the convergence of vectors. -/
structure NaturalRepresentation.IsHom (E E' : NaturalRepresentation Γ m)
    (f : ∀ A, E.space A →ₗ[ℂ] E'.space A) : Prop where
  action : ∀ A x, f A (E.action A x) = E'.action A (f A x)
  map : ∀ {A A' : AssembledMap Γ m} (I : A.Iso A') x, f A' (E.map I x) = E'.map I (f A x)
  tendsTo : ∀ {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m}
    {h : ∀ v k, (A.part v).carrier → ((D k).part v).carrier},
    (∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (h v)) →
      ∀ {x : ∀ k, E.space (D k)} {x₀ : E.space A}, E.TendsTo h x x₀ →
        E'.TendsTo h (fun k => f (D k) (x k)) (f A x₀)

namespace TorusBundle.HasFibres

/-- The zero vectors converge. -/
theorem tendsTo_zero {E : NaturalRepresentation Γ m}
    {B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)} (hB : B.HasFibres E)
    {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m}
    {h : ∀ v k, (A.part v).carrier → ((D k).part v).carrier}
    (H : ∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (h v)) :
    E.TendsTo h (fun _ => 0) 0 := by
  obtain ⟨ε, -, -, h3⟩ := hB
  refine (h3 H _ _).2 fun i E F hN a ha p h' H' φ hφ e he γ hγ hl => ?_
  simp

variable [Nonempty (AssembledMap Γ m)] (hg : ∀ v, 2 < 2 * (Γ.genus v : ℕ) + numPoints Γ m v)

/-- **Folded exact sequences**: if two homomorphisms of natural representations have the ranges of
each other as their kernels, then the torus bundles have the same equivariant Euler class, and so
have their parts with the weights in a set `p`. -/
theorem eulerClass_eq_of_exact {E E' : NaturalRepresentation Γ m}
    {B B' : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)} (hB : B.HasFibres E)
    (hB' : B'.HasFibres E') {f : ∀ A, E.space A →ₗ[ℂ] E'.space A}
    {f' : ∀ A, E'.space A →ₗ[ℂ] E.space A} (hf : E.IsHom E' f) (hf' : E'.IsHom E f')
    (h : ∀ A, Exact (f A) (f' A)) (h' : ∀ A, Exact (f' A) (f A)) (p : ℂ → Prop) :
    (B.restrict fun i => p (B.weight i)).eulerClass hg =
      (B'.restrict fun i => p (B'.weight i)).eulerClass hg := by
  obtain ⟨A₀⟩ := ‹Nonempty (AssembledMap Γ m)›
  choose u i j hA using exists_isAssembly (N := numPoints Γ m) (fun _ hv => (if_neg hv).symm)
    fun v hv => A₀.isAssembly.exists_slotVertex_eq hv
  let A (C) : AssembledMap Γ m := ⟨C, u C, i C, j C, hA C⟩
  have key {E E' : NaturalRepresentation Γ m}
      {B B' : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)} (hB : B.HasFibres E)
      (hB' : B'.HasFibres E') {f} (hf : E.IsHom E' f) : IsHom fun C =>
        (hB'.choose (A C)).toLinearMap ∘ₗ f (A C) ∘ₗ (hB.choose (A C)).symm.toLinearMap := by
    obtain ⟨h1, h2, h3⟩ := hB.choose_spec
    obtain ⟨h1', h2', h3'⟩ := hB'.choose_spec
    refine ⟨fun C x => ?_, fun {C C'} u hu x => ?_, fun {C D k} H x x₀ hx => ?_⟩
    · obtain ⟨y, rfl⟩ := (hB.choose (A C)).surjective x
      rw [← h1 (A C) y]
      simpa [hf.action] using h1' (A C) (f (A C) y)
    · obtain ⟨H, hH, hi, hj⟩ := (hA C).exists_isIso (hA C') (φ := fun v => (u v).toEquiv)
        fun v _ => ⟨u v, hu v, rfl⟩
      let I : (A C).Iso (A C') := ⟨H, u, hH, hu, hi, hj⟩
      obtain ⟨y, rfl⟩ := (hB.choose (A C)).surjective x
      rw [← h2 I y]
      simpa [hf.map I] using h2' I (f (A C) y)
    · refine (h3' (A := A C) (D := fun k => A (D k)) H _ _).1 (hf.tendsTo H ((h3 H _ _).2 ?_))
      simpa using hx
  have hex {M M' N N' : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
      [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N'] (ε : M ≃ₗ[ℂ] N)
      (ε' : M' ≃ₗ[ℂ] N') {f : M →ₗ[ℂ] M'} {f' : M' →ₗ[ℂ] M} (h : Exact f f') :
      Exact (ε'.toLinearMap ∘ₗ f ∘ₗ ε.symm.toLinearMap)
        (ε.toLinearMap ∘ₗ f' ∘ₗ ε'.symm.toLinearMap) := fun y => by
    refine ε.map_eq_zero_iff.trans ((h _).trans ⟨fun ⟨x, hx⟩ => ⟨ε x, ?_⟩, fun ⟨x, hx⟩ =>
      ⟨ε.symm x, ?_⟩⟩)
    · simp [hx]
    · simp [← hx]
  obtain ⟨δ, hδ⟩ := exists_isIso_of_exact (key hB hB' hf) (key hB' hB hf')
    (fun C => hex _ _ (h (A C))) fun C => hex _ _ (h' (A C))
  exact hδ.eulerClass_restrict_eq hg p

variable {E₀ E₁ E₂ E₃ E₄ : NaturalRepresentation Γ m}
  {B₀ B₁ B₂ B₃ B₄ : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}

/-- **Exact sequences with five terms**: the product of the Euler classes of the second and the
fourth is that of the others, and so for the parts with the weights in a set `p`. -/
theorem eulerClass_mul_eq_mul (h₀ : B₀.HasFibres E₀) (h₁ : B₁.HasFibres E₁) (h₂ : B₂.HasFibres E₂)
    (h₃ : B₃.HasFibres E₃) (h₄ : B₄.HasFibres E₄)
    {f₀ : ∀ A, E₀.space A →ₗ[ℂ] E₁.space A} {f₁ : ∀ A, E₁.space A →ₗ[ℂ] E₂.space A}
    {f₂ : ∀ A, E₂.space A →ₗ[ℂ] E₃.space A} {f₃ : ∀ A, E₃.space A →ₗ[ℂ] E₄.space A}
    (hf₀ : E₀.IsHom E₁ f₀) (hf₁ : E₁.IsHom E₂ f₁) (hf₂ : E₂.IsHom E₃ f₂) (hf₃ : E₃.IsHom E₄ f₃)
    (h_inj : ∀ A, Injective (f₀ A)) (h_ex₁ : ∀ A, Exact (f₀ A) (f₁ A))
    (h_ex₂ : ∀ A, Exact (f₁ A) (f₂ A)) (h_ex₃ : ∀ A, Exact (f₂ A) (f₃ A))
    (h_surj : ∀ A, Surjective (f₃ A)) (p : ℂ → Prop) :
    (B₁.restrict fun i => p (B₁.weight i)).eulerClass hg *
        (B₃.restrict fun i => p (B₃.weight i)).eulerClass hg =
      (B₀.restrict fun i => p (B₀.weight i)).eulerClass hg *
        (B₂.restrict fun i => p (B₂.weight i)).eulerClass hg *
          (B₄.restrict fun i => p (B₄.weight i)).eulerClass hg := by
  have h1 := (h₁.sum h₃).eulerClass_eq_of_exact hg ((h₀.sum h₂).sum h₄)
    (f := fun A => ((0 : _ →ₗ[ℂ] E₀.space A).prod (f₁ A ∘ₗ .fst ℂ _ _)).prod (f₃ A ∘ₗ .snd ℂ _ _))
    (f' := fun A => (f₀ A ∘ₗ .fst ℂ _ _ ∘ₗ .fst ℂ _ _).prod (f₂ A ∘ₗ .snd ℂ _ _ ∘ₗ .fst ℂ _ _))
    ⟨fun A x => Prod.ext (Prod.ext (map_zero (E₀.action A)).symm (hf₁.action A x.1))
      (hf₃.action A x.2),
      fun I x => Prod.ext (Prod.ext (map_zero (E₀.map I)).symm (hf₁.map I x.1)) (hf₃.map I x.2),
      fun H _ _ hx => ⟨⟨h₀.tendsTo_zero H, hf₁.tendsTo H hx.1⟩, hf₃.tendsTo H hx.2⟩⟩
    ⟨fun A x => Prod.ext (hf₀.action A x.1.1) (hf₂.action A x.1.2),
      fun I x => Prod.ext (hf₀.map I x.1.1) (hf₂.map I x.1.2),
      fun H _ _ hx => ⟨hf₀.tendsTo H hx.1.1, hf₂.tendsTo H hx.1.2⟩⟩
    (fun A y => ?_) (fun A x => ?_) p
  · rwa [eulerClass_restrict_sum, eulerClass_restrict_sum, eulerClass_restrict_sum] at h1
  · obtain ⟨⟨x₀, x₂⟩, x₄⟩ := y
    refine ⟨fun h5 => ?_, ?_⟩
    · obtain ⟨x₁, rfl⟩ := (h_ex₂ A x₂).1 (congrArg Prod.snd h5)
      obtain ⟨x₃, rfl⟩ := h_surj A x₄
      obtain rfl := h_inj A ((congrArg Prod.fst h5).trans (map_zero (f₀ A)).symm)
      exact ⟨(x₁, x₃), rfl⟩
    · rintro ⟨⟨x₁, x₃⟩, h5⟩
      obtain rfl : 0 = x₀ := congrArg (fun y => y.1.1) h5
      obtain rfl : f₁ A x₁ = x₂ := congrArg (fun y => y.1.2) h5
      exact Prod.ext (map_zero (f₀ A)) ((h_ex₂ A _).2 ⟨x₁, rfl⟩)
  · obtain ⟨x₁, x₃⟩ := x
    refine ⟨fun h5 => ?_, ?_⟩
    · obtain ⟨x₀, rfl⟩ := (h_ex₁ A x₁).1 (congrArg (fun y => y.1.2) h5)
      obtain ⟨x₂, rfl⟩ := (h_ex₃ A x₃).1 (congrArg Prod.snd h5)
      exact ⟨((x₀, x₂), 0), rfl⟩
    · rintro ⟨⟨⟨x₀, x₂⟩, x₄⟩, h5⟩
      obtain rfl : f₀ A x₀ = x₁ := congrArg Prod.fst h5
      obtain rfl : f₂ A x₂ = x₃ := congrArg Prod.snd h5
      exact Prod.ext (Prod.ext rfl ((h_ex₁ A _).2 ⟨x₀, rfl⟩)) ((h_ex₃ A _).2 ⟨x₂, rfl⟩)

end TorusBundle.HasFibres

end GromovWitten.FixedMaps
