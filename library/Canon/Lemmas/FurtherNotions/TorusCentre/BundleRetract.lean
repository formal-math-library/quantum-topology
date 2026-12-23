/-
The twisted cocentres of the endomorphisms of two vector bundles on a projective scheme.
-/
import Canon.Lemmas.FurtherNotions.TorusCentre.BundleAutomorphisms
import Canon.Lemmas.FurtherNotions.TorusCentre.RegularDimension
import Canon.Lemmas.FurtherNotions.TorusCentre.TwistedExtensions
import Canon.Lemmas.StatementNotions.GenusOne.TwoOrders

/-!
# Two bundles on a projective scheme

Let `C` and `C'` be vector bundles on a projective scheme over a regular ring `R`, with small
fibres.  Let the algebra `B` be the ring of endomorphisms of `C'`, and let the one of `C` be free
over the algebra `A`, with a basis of global functions.  If an automorphism of the scheme after a
flat base change lifts to both bundles, the twisted cocentre of `A` is a direct summand of the one
of `B`, up to the trace of the automorphism on the basis.

## Main results

* `FurtherNotions.TorusCentre.exists_retract_of_bundles`
-/

universe u

open CategoryTheory MulOpposite StatementNotions.GenusOne TensorProduct

namespace FurtherNotions.TorusCentre

/-- **The retract**: vector bundles with a common automorphism. -/
theorem exists_retract_of_bundles {R K A B V W : Type u} [CommRing R] [IsDomain R] [IsRegularRing R]
    [Field K] [Algebra R K] [FaithfulSMul R K] [Algebra.IsAlgebraic R K] {ι : Type} [Fintype ι]
    [Nonempty ι] {x : ι → K} [Ring A] [Algebra R A] [Module.Finite R A] [Module.Projective R A]
    [Ring B] [Algebra R B] [Module.Finite R B] [Module.Projective R B] [AddCommGroup V] [Module R V]
    [Module K V] [IsScalarTower R K V] [FiniteDimensional K V] [Module A V] [SMulCommClass K A V]
    [IsScalarTower R A V] [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]
    [Nontrivial W] [Module B W] [SMulCommClass K B W] [IsScalarTower R B W] {d : ℕ}
    (hd : ringKrullDim R ≤ d) [∀ i, IsRegularRing (chartRing R x i)]
    (hO : ∀ i, IsIntegrallyClosedIn (chartRing R x i) K) (hfib : HasSmallFibres R x)
    (hA : ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
      [Module.Finite R M] [Module.Projective R M], Module.Projective A M)
    (hB : ∀ (M : Type u) [AddCommGroup M] [Module B M] [Module R M] [IsScalarTower R B M]
      [Module.Finite R M] [Module.Projective R M], Module.Projective B M)
    (τ : B →ₗ[R] R) (hτ : ∀ f : B →ₗ[R] R, ∃! c : B, ∀ b, f b = τ (b * c))
    {C : ∀ i, Submodule (chartRing R x i) V} (hC : IsVectorBundle x C)
    {C' : ∀ i, Submodule (chartRing R x i) W} (hC' : IsVectorBundle x C')
    (hCA : ∀ i (a : A), ∀ v ∈ C i, a • v ∈ C i) (hCB : ∀ i (b : B), ∀ w ∈ C' i, b • w ∈ C' i)
    {m : ℕ} {c : Fin m → K} (hc : ∀ i j, c j ∈ chartRing R x i)
    (hEA : ∀ g : Module.End K V, (∀ i, ∀ v ∈ C i, g v ∈ C i) →
      ∃! a : Fin m → A, ∀ v, g v = ∑ j, c j • a j • v)
    (hEB : ∀ g : Module.End K W, (∀ i, ∀ w ∈ C' i, g w ∈ C' i) → ∃ b : B, ∀ w, g w = b • w)
    {S F : Type*} [CommRing S] [Algebra R S] [Module.Flat R S] [CommRing F] [Algebra R F]
    [Algebra S F] [IsScalarTower R S F] [Algebra K F] [IsScalarTower R K F]
    (hF : Function.Injective (functionMap R K S F)) {ψ : S ≃+* S} {κ : F ≃+* F} {u : Fˣ}
    {σ : F ⊗[K] V ≃+ F ⊗[K] V} (hσ : IsBundleAut S C κ u σ) {σ' : F ⊗[K] W ≃+ F ⊗[K] W}
    (hσ' : IsBundleAut S C' κ u σ') {θ : S ⊗[R] A ≃+* S ⊗[R] A} (hθ : ∀ s, θ (s ⊗ₜ 1) = ψ s ⊗ₜ 1)
    (hσA : ∀ a v, σ (vectorAction R K S F V A a v) = vectorAction R K S F V A (θ a) (σ v))
    {η : S ⊗[R] B ≃+* S ⊗[R] B} (hη : ∀ s, η (s ⊗ₜ 1) = ψ s ⊗ₜ 1)
    (hσB : ∀ b w, σ' (vectorAction R K S F W B b w) = vectorAction R K S F W B (η b) (σ' w))
    {M : Fin m → Fin m → S}
    (hM : ∀ j, κ (algebraMap K F (c j)) = ∑ k, algebraMap S F (M j k) * algebraMap K F (c k)) :
    ∃ (i : (S ⊗[R] A) ⧸ twistedCommutators S (θ : S ⊗[R] A →+* S ⊗[R] A) →ₗ[S]
        (S ⊗[R] B) ⧸ twistedCommutators S (η : S ⊗[R] B →+* S ⊗[R] B))
      (t : (S ⊗[R] B) ⧸ twistedCommutators S (η : S ⊗[R] B →+* S ⊗[R] B) →ₗ[S]
        (S ⊗[R] A) ⧸ twistedCommutators S (θ : S ⊗[R] A →+* S ⊗[R] A)),
      ∀ z, t (i z) = (∑ j, M j j) • z := by
  have hR (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :=
    hasProjectiveDimensionLT_of_isRegularRing hd M
  obtain ⟨n, h⟩ := exists_subsingleton_ext hd hO hfib hC hC' hCB hEB τ hτ fun M hM => by
    let : Module R M := Module.compHom M (algebraMap R B)
    have : IsScalarTower R B M := .of_compHom R B M
    have : Module.Finite R M := .trans B M
    exact ⟨d, hasProjectiveDimensionLT_of_restrictScalars hB d M (hR M)⟩
  obtain ⟨Y, hY, hfin, hspan, hEnd, hext⟩ := h n le_rfl
  have : SMulCommClass B K W := .symm _ _ _
  have : SMulCommClass A K V := .symm _ _ _
  -- the action of `A` on the right
  have hYA (a : A) (f) (hf : f ∈ Y) : f ∘ₗ Module.toModuleEnd K V a ∈ Y :=
    (hY _).2 fun i v hv => (hY f).1 hf i _ (hCA i a v hv)
  let : Module Aᵐᵒᵖ Y :=
    { smul := fun a f => ⟨_, hYA a.unop f f.2⟩
      one_smul := fun f => Subtype.ext (LinearMap.ext fun v => congrArg f.1 (one_smul A v))
      mul_smul := fun a b f => Subtype.ext (LinearMap.ext fun v =>
        congrArg f.1 (mul_smul b.unop a.unop v))
      smul_zero := fun a => rfl
      smul_add := fun a f g => rfl
      add_smul := fun a b f => Subtype.ext (LinearMap.ext fun v =>
        (congrArg f.1 (add_smul a.unop b.unop v)).trans (map_add _ _ _))
      zero_smul := fun f => Subtype.ext (LinearMap.ext fun v =>
        (congrArg f.1 (zero_smul A v)).trans (map_zero _)) }
  have hop (a : A) (f : Y) (v : V) : (op a • f : Y).1 v = f.1 (a • v) := rfl
  have : IsScalarTower R Aᵐᵒᵖ Y := ⟨fun r a f => Subtype.ext (LinearMap.ext fun v =>
    (congrArg f.1 (smul_assoc r a.unop v)).trans (f.1.map_smul_of_tower _ _))⟩
  have : SMulCommClass B Aᵐᵒᵖ Y := ⟨fun b a f => rfl⟩
  -- the basis
  let w (j : Fin m) : Y →ₗ[B] Y :=
    { toFun := fun f => ⟨c j • f, (hY _).2 fun i v hv => by
        rw [LinearMap.smul_apply, smul_comm]
        exact (C' i).smul_mem (⟨c j, hc i j⟩ : chartRing R x i) ((hY f).1 f.2 i v hv)⟩
      map_add' := fun f g => Subtype.ext (smul_add _ _ _)
      map_smul' := fun b f => Subtype.ext (smul_comm _ _ _) }
  have hw (j) (a : A) (f : Y) : w j (op a • f) = op a • w j f := rfl
  have hsum (a : Fin m → A) (f : Y) (v : V) :
      (∑ j, op (a j) • w j f : Y).1 v = f.1 (∑ j, c j • a j • v) := by
    rw [Submodule.coe_sum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_smul f.1 _ _).symm
  have hsep {v v' : V} (h : ∀ f : Y, f.1 v = f.1 v') : v = v' := by
    have h1 : LinearMap.applyₗ (R := K) (M₂ := W) v = LinearMap.applyₗ v' :=
      LinearMap.ext_on hspan fun f hf => h ⟨f, hf⟩
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
    intro l
    have h2 : l v • w₀ = l v' • w₀ := congr($h1 (l.smulRight w₀))
    rw [map_sub, sub_eq_zero, smul_left_injective K hw₀ h2]
  have hwY (u : Y →ₗ[B] Y) : ∃! a : Fin m → A, ∀ f, u f = ∑ j, op (a j) • w j f := by
    obtain ⟨g, hg, hu⟩ := hEnd u
    refine (existsUnique_congr fun a => ?_).2 (hEA g hg)
    refine ⟨fun h v => hsep fun f => ?_, fun h f => Subtype.ext (LinearMap.ext fun v => ?_)⟩
    · rw [← hsum, ← h, hu]
      rfl
    · rw [hsum, ← h, hu]
      rfl
  have hproj : Module.Projective R (Y →ₗ[B] Y) := by
    let l : (Fin m → A) →ₗ[R] Y →ₗ[B] Y :=
      { toFun := fun a => ∑ j, rightMul B Y (a j) ∘ₗ w j
        map_add' := fun a b => by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => LinearMap.ext fun f =>
            add_smul (op (a j)) (op (b j)) (w j f)
        map_smul' := fun r a => by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => LinearMap.ext fun f => smul_assoc r (op (a j)) _ }
    have hl (a f) : l a f = ∑ j, op (a j) • w j f := LinearMap.sum_apply _ _ f
    have : Module.Projective R (Fin m → A) :=
      .of_equiv (DFinsupp.linearEquivFunOnFintype (R := R) (M := fun _ : Fin m => A))
    refine .of_equiv (LinearEquiv.ofBijective l ⟨fun a b h => ?_, fun u => ?_⟩)
    · exact (hwY (l b)).unique (fun f => h ▸ hl a f) (hl b)
    · obtain ⟨a, ha, -⟩ := hwY u
      exact ⟨a, LinearMap.ext fun f => (hl a f).trans (ha f).symm⟩
  obtain ⟨φ, hφB, hφA, hφw⟩ := exists_twistedHoms_aut hF hC hσ hσ' hσA hσB n Y.subtype
    Subtype.val_injective (fun g => by simp [hY]) (fun a y v => rfl) (w := w) (fun j y => rfl) hM
  exact exists_retract_twistedCommutators (fun M => ⟨d, hR M⟩) hA hB (hext hproj) w hw hwY ψ θ hθ η
    hη φ hφB hφA M hφw

end FurtherNotions.TorusCentre
