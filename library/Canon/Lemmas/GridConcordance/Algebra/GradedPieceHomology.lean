/-
The homology of the pieces of the associated graded of a graded filtered differential module.
-/
import Canon.Algebra.GradedEulerChar
import Canon.Lemmas.Homology.EulerPoincare
import Canon.Lemmas.Homology.Subquotient

/-!
# The homology of the associated graded complex

Let `M` be a module with a grading `G : ℤ → Submodule R M`, an increasing filtration
`F : ℤ → Submodule R M` and a differential `d` that lowers the degree by one and keeps every
level.  The homology of the piece of degree `m` and level `a` of the associated graded complex
is the quotient of the elements of degree `m` and level `a` whose differential has level `a - 1`
by the sum of the boundaries of the elements of degree `m + 1` and level `a` and of the elements
of degree `m` and level `a - 1`.

## Main definitions and results

* `GridConcordance.GradedPieceHomology G F d m a`: this homology.
* `GridConcordance.nonempty_gradedPieceHomology_equiv`: maps of degree zero that keep the levels,
  homotopy inverse to each other by homotopies that keep the levels, induce isomorphisms.
* `GridConcordance.gradedEulerChar_gradedPieceHomology`: for a complex on finitely many
  generators the graded Euler characteristic of these groups is the signed count of the
  generators.
-/

open Module

universe u v w

namespace GridConcordance

section General

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The elements of degree `m` and level `a` whose differential has level `a - 1`. -/
def gradedPieceCycles (G F : ℤ → Submodule R M) (d : M →ₗ[R] M) (m a : ℤ) : Submodule R M :=
  G m ⊓ F a ⊓ (F (a - 1)).comap d

/-- The boundaries of the elements of degree `m + 1` and level `a`, with the elements of degree
`m` and level `a - 1`. -/
def gradedPieceBoundaries (G F : ℤ → Submodule R M) (d : M →ₗ[R] M) (m a : ℤ) : Submodule R M :=
  (G (m + 1) ⊓ F a).map d ⊔ G m ⊓ F (a - 1)

/-- The homology in degree `m` of the piece of level `a` of the associated graded complex. -/
abbrev GradedPieceHomology (G F : ℤ → Submodule R M) (d : M →ₗ[R] M) (m a : ℤ) : Type v :=
  Submodule.subquotient (gradedPieceCycles G F d m a) (gradedPieceBoundaries G F d m a)

variable {G F : ℤ → Submodule R M} {d : M →ₗ[R] M}

/-- An element is a cycle of the piece when it has degree `m` and level `a` and its differential
has level `a - 1`. -/
theorem mem_gradedPieceCycles {m a : ℤ} {x : M} :
    x ∈ gradedPieceCycles G F d m a ↔ (x ∈ G m ∧ x ∈ F a) ∧ d x ∈ F (a - 1) := by
  simp [gradedPieceCycles]

variable {M' : Type w} [AddCommGroup M'] [Module R M'] {G' F' : ℤ → Submodule R M'}
  {d' : M' →ₗ[R] M'}

/-- A chain map of degree zero that keeps the levels carries cycles of a piece to cycles. -/
theorem map_mem_gradedPieceCycles (f : M →ₗ[R] M') (hf : ∀ x, f (d x) = d' (f x))
    (hfG : ∀ m, ∀ x ∈ G m, f x ∈ G' m) (hfF : ∀ a, ∀ x ∈ F a, f x ∈ F' a) {m a : ℤ} {x : M}
    (hx : x ∈ gradedPieceCycles G F d m a) : f x ∈ gradedPieceCycles G' F' d' m a := by
  rw [mem_gradedPieceCycles] at hx ⊢
  exact ⟨⟨hfG m x hx.1.1, hfF a x hx.1.2⟩, hf x ▸ hfF (a - 1) _ hx.2⟩

/-- A chain map of degree zero that keeps the levels carries boundaries of a piece to
boundaries. -/
theorem map_mem_gradedPieceBoundaries (f : M →ₗ[R] M') (hf : ∀ x, f (d x) = d' (f x))
    (hfG : ∀ m, ∀ x ∈ G m, f x ∈ G' m) (hfF : ∀ a, ∀ x ∈ F a, f x ∈ F' a) {m a : ℤ} {x : M}
    (hx : x ∈ gradedPieceBoundaries G F d m a) : f x ∈ gradedPieceBoundaries G' F' d' m a := by
  simp only [gradedPieceBoundaries, Submodule.mem_sup, Submodule.mem_map, Submodule.mem_inf]
    at hx ⊢
  obtain ⟨_, ⟨y, ⟨hyG, hyF⟩, rfl⟩, w, ⟨hwG, hwF⟩, rfl⟩ := hx
  exact ⟨d' (f y), ⟨f y, ⟨hfG _ y hyG, hfF a y hyF⟩, rfl⟩, f w,
    ⟨hfG m w hwG, hfF _ w hwF⟩, by rw [map_add, hf]⟩

/-- **Homotopy invariance.**  Maps of degree zero that keep the levels and whose composites
differ from the identities by homotopies of degree one that keep the levels induce isomorphisms
of the homology of the associated graded complexes. -/
theorem nonempty_gradedPieceHomology_equiv (hd : ∀ m, ∀ x ∈ G m, d x ∈ G (m - 1))
    (hd' : ∀ m, ∀ x ∈ G' m, d' x ∈ G' (m - 1))
    (f : M →ₗ[R] M') (g : M' →ₗ[R] M) (k : M →ₗ[R] M) (k' : M' →ₗ[R] M')
    (hf : f ∘ₗ d = d' ∘ₗ f) (hg : g ∘ₗ d' = d ∘ₗ g)
    (hfG : ∀ m, ∀ x ∈ G m, f x ∈ G' m) (hgG : ∀ m, ∀ y ∈ G' m, g y ∈ G m)
    (hfF : ∀ a, ∀ x ∈ F a, f x ∈ F' a) (hgF : ∀ a, ∀ y ∈ F' a, g y ∈ F a)
    (hkG : ∀ m, ∀ x ∈ G m, k x ∈ G (m + 1)) (hkF : ∀ a, ∀ x ∈ F a, k x ∈ F a)
    (hkG' : ∀ m, ∀ y ∈ G' m, k' y ∈ G' (m + 1)) (hkF' : ∀ a, ∀ y ∈ F' a, k' y ∈ F' a)
    (hgf : g ∘ₗ f = LinearMap.id - d ∘ₗ k - k ∘ₗ d)
    (hfg : f ∘ₗ g = LinearMap.id - d' ∘ₗ k' - k' ∘ₗ d') (m a : ℤ) :
    Nonempty (GradedPieceHomology G F d m a ≃ₗ[R] GradedPieceHomology G' F' d' m a) := by
  have hf : ∀ x, f (d x) = d' (f x) := LinearMap.congr_fun hf
  have hg : ∀ y, g (d' y) = d (g y) := LinearMap.congr_fun hg
  have hgf : ∀ x, g (f x) - x = -(d (k x) + k (d x)) := fun x => by
    rw [← LinearMap.comp_apply g, hgf]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    abel
  have hfg : ∀ y, f (g y) - y = -(d' (k' y) + k' (d' y)) := fun y => by
    rw [← LinearMap.comp_apply f, hfg]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    abel
  let φ : GradedPieceHomology G F d m a →ₗ[R] GradedPieceHomology G' F' d' m a :=
    Submodule.mapQ _ _ (f.restrict fun _ hx => map_mem_gradedPieceCycles f hf hfG hfF hx)
      fun _ hx => map_mem_gradedPieceBoundaries f hf hfG hfF hx
  let ψ : GradedPieceHomology G' F' d' m a →ₗ[R] GradedPieceHomology G F d m a :=
    Submodule.mapQ _ _ (g.restrict fun _ hy => map_mem_gradedPieceCycles g hg hgG hgF hy)
      fun _ hy => map_mem_gradedPieceBoundaries g hg hgG hgF hy
  refine ⟨LinearEquiv.ofLinearMap φ ψ (LinearMap.ext fun y => ?_) (LinearMap.ext fun x => ?_)⟩
  · obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine (Submodule.Quotient.eq _).2 ?_
    change f (g y) - y ∈ gradedPieceBoundaries G' F' d' m a
    rw [mem_gradedPieceCycles] at hy
    rw [hfg]
    refine neg_mem (Submodule.add_mem_sup ⟨k' y, ⟨hkG' m y hy.1.1, hkF' a y hy.1.2⟩, rfl⟩
      ⟨?_, hkF' _ _ hy.2⟩)
    simpa using hkG' _ _ (hd' m y hy.1.1)
  · obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (Submodule.Quotient.eq _).2 ?_
    change g (f x) - x ∈ gradedPieceBoundaries G F d m a
    rw [mem_gradedPieceCycles] at hx
    rw [hgf]
    refine neg_mem (Submodule.add_mem_sup ⟨k x, ⟨hkG m x hx.1.1, hkF a x hx.1.2⟩, rfl⟩
      ⟨?_, hkF _ _ hx.2⟩)
    simpa using hkG _ _ (hd m x hx.1.1)

end General

section Generators

variable {K : Type u} [Field K] {X : Type v} [Fintype X]

omit [Fintype X] in
/-- The part of a function on the generators that is supported on the generators of level `a`. -/
private def pieceProj (A : X → ℤ) (a : ℤ) : (X → K) →ₗ[K] (X → K) where
  toFun f x := if A x = a then f x else 0
  map_add' f g := funext fun x => by by_cases h : A x = a <;> simp [h]
  map_smul' c f := funext fun x => by by_cases h : A x = a <;> simp [h]

omit [Fintype X] in
/-- The part of a differential that keeps the level, on functions on the generators. -/
private def levelPart (A : X → ℤ) (d : (X → K) →ₗ[K] (X → K)) : (X → K) →ₗ[K] (X → K) :=
  LinearMap.pi fun y => (LinearMap.proj y) ∘ₗ d ∘ₗ pieceProj A (A y)

variable {M A : X → ℤ} {G F : ℤ → Submodule K (X → K)} {d : (X → K) →ₗ[K] (X → K)}

/-- **The Euler characteristic of a complex on finitely many generators.**  If every generator
`x` has a degree `M x` and a level `A x`, the differential squares to zero, lowers the degree by
one and does not raise the level, then the graded Euler characteristic of the homology of the
associated graded complex is the signed count `∑ x, (-1) ^ (M x) t ^ (A x)`. -/
theorem gradedEulerChar_gradedPieceHomology
    (hG : ∀ m, ∀ f : X → K, f ∈ G m ↔ ∀ x, f x ≠ 0 → M x = m)
    (hF : ∀ a, ∀ f : X → K, f ∈ F a ↔ ∀ x, f x ≠ 0 → A x ≤ a)
    (hdd : ∀ f, d (d f) = 0) (hdG : ∀ m, ∀ f ∈ G m, d f ∈ G (m - 1))
    (hdF : ∀ a, ∀ f ∈ F a, d f ∈ F a) :
    Module.gradedEulerChar K (fun m a => GradedPieceHomology G F d m a) =
      ∑ x, AddMonoidAlgebra.single (A x) ((M x).negOnePow : ℤ) := by
  classical
  let P : ℤ → ℤ → Submodule K (X → K) := fun i a =>
    { carrier := {f | ∀ x, f x ≠ 0 → (-M x, A x) = (i, a)}
      add_mem' := fun {f g} hf hg x hx => by
        by_cases h : f x = 0
        · exact hg x (by simpa [h] using hx)
        · exact hf x h
      zero_mem' := fun x hx => absurd rfl hx
      smul_mem' := fun c f hf x hx => hf x (right_ne_zero_of_mul hx) }
  have hP : ∀ i a, ∀ f : X → K, f ∈ P i a ↔ ∀ x, f x ≠ 0 → (-M x, A x) = (i, a) :=
    fun _ _ _ => Iff.rfl
  have hProj : ∀ a f x, pieceProj (K := K) A a f x = if A x = a then f x else 0 :=
    fun _ _ _ => rfl
  have hLev : ∀ f y, levelPart A d f y = d (pieceProj A (A y) f) y := fun _ _ => rfl
  have hPG : ∀ i a f, f ∈ P i a → f ∈ G (-i) ∧ f ∈ F a := fun i a f hf => by
    constructor
    · rw [hG]; intro x hx; have := (Prod.ext_iff.1 (hf x hx)).1; omega
    · rw [hF]; intro x hx; exact (Prod.ext_iff.1 (hf x hx)).2.le
  have hPfix : ∀ i a f, f ∈ P i a → ∀ b, pieceProj A b f = if b = a then f else 0 := by
    intro i a f hf b
    funext x
    rw [hProj]
    by_cases hx : f x = 0
    · split_ifs <;> simp [hx]
    · obtain ⟨-, h2⟩ := Prod.ext_iff.1 (hf x hx)
      split_ifs <;> simp_all
  -- the projection of an element of level `a` differs from it by an element of level `a - 1`
  have hdiff : ∀ a f, f ∈ F a → f - pieceProj A a f ∈ F (a - 1) := by
    intro a f hf
    rw [hF] at hf ⊢
    intro x hx
    rw [Pi.sub_apply, hProj] at hx
    by_cases h : A x = a
    · simp [h] at hx
    · simp only [h, if_false, sub_zero] at hx
      have := hf x hx
      omega
  have hlow : ∀ a f, f ∈ F (a - 1) → pieceProj A a f = 0 := by
    intro a f hf
    rw [hF] at hf
    funext x
    rw [hProj]
    split_ifs with h
    · by_contra hx
      have := hf x hx
      omega
    · rfl
  have hdproj : ∀ a f, f ∈ F a → pieceProj A a (d f) = pieceProj A a (d (pieceProj A a f)) := by
    intro a f hf
    have h := hlow a _ (hdF _ _ (hdiff a f hf))
    rwa [map_sub, map_sub, sub_eq_zero] at h
  have hFproj : ∀ a f, pieceProj A a f ∈ F a := by
    intro a f
    rw [hF]
    intro x hx
    rw [hProj] at hx
    split_ifs at hx with h
    · exact h.le
    · exact absurd rfl hx
  have hsq : ∀ f, levelPart A d (levelPart A d f) = 0 := by
    intro f
    funext y
    rw [hLev]
    have h1 : pieceProj A (A y) (levelPart A d f) =
        pieceProj A (A y) (d (pieceProj A (A y) f)) := by
      funext x
      simp only [hProj]
      split_ifs with h
      · rw [hLev, h]
      · rfl
    have h2 := congrFun (hdproj (A y) _ (hdF _ _ (hFproj (A y) f))) y
    simp only [hProj, if_true, hdd, Pi.zero_apply] at h2
    rw [h1]
    exact h2.symm
  have hLP : ∀ i a f, f ∈ P i a → levelPart A d f = pieceProj A a (d f) := by
    intro i a f hf
    funext y
    rw [hLev, hProj, hPfix i a f hf]
    split_ifs with h <;> simp
  have hPd : ∀ i a, ∀ f ∈ P i a, levelPart A d f ∈ P (i + 1) a := by
    intro i a f hf
    rw [hLP i a f hf, hP]
    intro x hx
    rw [hProj] at hx
    split_ifs at hx with h
    · have := (hG _ _).1 (hdG _ f (hPG i a f hf).1) x hx
      ext <;> simp only
      · omega
      · exact h
    · exact absurd rfl hx
  have hprojP : ∀ m a f, f ∈ G m → pieceProj A a f ∈ P (-m) a := by
    intro m a f hf x hx
    rw [hProj] at hx
    split_ifs at hx with h
    · rw [(hG _ _).1 hf x hx, h]
    · exact absurd rfl hx
  have hkey : ∀ m a : ℤ, finrank K (GradedPieceHomology G F d m a) =
      finrank K (EulerPoincare.cycles (levelPart A d) (P (-m) a) ⧸
        EulerPoincare.boundaries (levelPart A d) (P (-m) a) (P (-m - 1) a)) := by
    intro m a
    have hmem : ∀ z ∈ gradedPieceCycles G F d m a,
        pieceProj A a z ∈ EulerPoincare.cycles (levelPart A d) (P (-m) a) := by
      intro z hz
      rw [mem_gradedPieceCycles] at hz
      refine ⟨?_, hprojP m a z hz.1.1⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hLP _ a _ (hprojP m a z hz.1.1),
        ← hdproj a z hz.1.2, hlow a _ hz.2]
    let φ : gradedPieceCycles G F d m a →ₗ[K]
        (EulerPoincare.cycles (levelPart A d) (P (-m) a) ⧸
          EulerPoincare.boundaries (levelPart A d) (P (-m) a) (P (-m - 1) a)) :=
      Submodule.mkQ _ ∘ₗ (pieceProj A a).restrict hmem
    have hsurj : Function.Surjective φ := by
      intro q
      obtain ⟨⟨p, hp⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hpP : p ∈ P (-m) a := hp.2
      obtain ⟨hpG, hpF⟩ := hPG _ a p hpP
      have hdp : d p ∈ F (a - 1) := by
        have h := hdiff a _ (hdF _ _ hpF)
        have h0 : levelPart A d p = 0 := hp.1
        rw [← hLP _ a p hpP, h0, sub_zero] at h
        exact h
      refine ⟨⟨p, mem_gradedPieceCycles.2 ⟨⟨by simpa using hpG, hpF⟩, hdp⟩⟩, ?_⟩
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      change pieceProj A a p = p
      rw [hPfix _ a p hpP]
      simp
    have hker : LinearMap.ker φ =
        (gradedPieceBoundaries G F d m a).comap (gradedPieceCycles G F d m a).subtype := by
      ext ⟨z, hz⟩
      rw [LinearMap.mem_ker, Submodule.mem_comap]
      refine (Submodule.Quotient.mk_eq_zero _).trans ?_
      change pieceProj A a z ∈ (P (-m - 1) a).map (levelPart A d) ↔
        z ∈ gradedPieceBoundaries G F d m a
      rw [mem_gradedPieceCycles] at hz
      constructor
      · rintro ⟨q, hq, hqz⟩
        obtain ⟨hqG, hqF⟩ := hPG _ a q hq
        have hqG' : q ∈ G (m + 1) := by
          rwa [show -(-m - 1) = m + 1 by omega] at hqG
        rw [gradedPieceBoundaries]
        have hzq : z - d q ∈ G m ⊓ F (a - 1) := by
          refine ⟨sub_mem hz.1.1 (by simpa using hdG _ q hqG'), ?_⟩
          have h := hdiff a _ (sub_mem hz.1.2 (hdF _ _ hqF))
          rwa [map_sub, ← hqz, hLP _ a q hq, sub_self, sub_zero] at h
        have := Submodule.add_mem_sup (S := (G (m + 1) ⊓ F a).map d)
          ⟨q, ⟨hqG', hqF⟩, rfl⟩ hzq
        simpa using this
      · intro hzb
        simp only [gradedPieceBoundaries, Submodule.mem_sup, Submodule.mem_map,
          Submodule.mem_inf] at hzb
        obtain ⟨_, ⟨y, ⟨hyG, hyF⟩, rfl⟩, w, ⟨hwG, hwF⟩, rfl⟩ := hzb
        have hy : pieceProj A a y ∈ P (-m - 1) a := by
          have := hprojP (m + 1) a y hyG
          rwa [show -(m + 1) = -m - 1 by omega] at this
        refine ⟨pieceProj A a y, hy, ?_⟩
        rw [hLP _ a _ hy, ← hdproj a y hyF, map_add, hlow a w hwF, add_zero]
    exact ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (φ.quotKerEquivOfSurjective hsurj)).finrank_eq
  have h := EulerPoincare.finsum_negOnePow_finrank_subquotient_of_generators (levelPart A d)
    (fun x => (-M x, A x)) P hP hsq hPd fun a => AddMonoidAlgebra.single a (1 : ℤ)
  simp only [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, Int.negOnePow_neg] at h
  rw [← h, Module.gradedEulerChar, ← finsum_comp_equiv
    ((Equiv.neg ℤ).prodCongr (Equiv.refl ℤ))]
  refine finsum_congr fun p => ?_
  change AddMonoidAlgebra.single p.2 (((-p.1).negOnePow : ℤ) *
    (finrank K (GradedPieceHomology G F d (-p.1) p.2) : ℤ)) = _
  rw [hkey, neg_neg, Int.negOnePow_neg]

end Generators

end GridConcordance
