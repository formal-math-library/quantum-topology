import Canon.Lemmas.Khovanov.ReducedDiagonal

/-!
# Reduced Khovanov homology is the homology of a quotient complex

The enhanced states of a planar diagram whose marked circle is labelled `x` span a subcomplex of
the Khovanov complex.  The reduced Khovanov homology is the homology of the quotient by it.

## Main result

* `KhovanovB.exists_reducedHomology_equiv_quotient`: this description of
  `KhovanovB.reducedHomology`.
-/

namespace KhovanovB

open Diagram

universe u

/-- An isomorphism of modules that carries one pair of submodules to another induces an isomorphism
of the subquotients. -/
theorem nonempty_subquotient_equiv {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) {K B : Submodule R M} {K' B' : Submodule R N}
    (hK : ∀ x, e x ∈ K' ↔ x ∈ K) (hB : ∀ x, e x ∈ B' ↔ x ∈ B) :
    Nonempty ((K ⧸ B.comap K.subtype) ≃ₗ[R] K' ⧸ B'.comap K'.subtype) := by
  have h : K.map (e : M →ₗ[R] N) = K' := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [hK]
    exact ⟨fun ⟨z, hz, h⟩ => e.injective h ▸ hz, fun hx => ⟨x, hx, rfl⟩⟩
  refine ⟨Submodule.Quotient.equiv _ _ ((e.submoduleMap K).trans (LinearEquiv.ofEq _ _ h)) ?_⟩
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨x, hx, h'⟩
    have h2 : e x.1 = y := congrArg Subtype.val h'
    exact h2 ▸ (hB x.1).2 hx
  · intro hy'
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨⟨x, (hK x).1 hy⟩, (hB x).1 hy', rfl⟩

variable (R : Type u) [CommRing R] {D : PD} (p : D.Edge)

/-- **Reduced Khovanov homology is the homology of a quotient complex.**  In the Khovanov complex
of a planar diagram let `S` be spanned by the enhanced states whose circle through the marked arc
`p` is labelled `x` (`true`).  The differential maps `S` to itself, and the reduced homology is the
homology of the quotient by `S`, with the shifts of Khovanov homology by the numbers `neg` and `pos`
of negative and positive crossings and the degree lowered by one. -/
theorem exists_reducedHomology_equiv_quotient (hD : D.IsPlanar) (o : D.Orientation) (i j : ℤ)
    {neg pos : ℕ} (hneg : neg = (Finset.univ.filter fun c => D.sign o c = -1).card)
    (hpos : pos = (Finset.univ.filter fun c => D.sign o c = 1).card)
    {S : Submodule R (EnhancedState D → R)} (hS : S = Submodule.span R
      {f | ∃ x, x.label (D.circleOf x.state p) = true ∧ f = Pi.single x 1}) :
    ∃ h : S ≤ S.comap (differential R D), Nonempty (reducedHomology R D o p i j ≃ₗ[R]
      ↥(LinearMap.ker (S.mapQ S (differential R D) h) ⊓
        (bracketPiece R D (i + neg) (j - pos + 2 * neg + 1)).map S.mkQ) ⧸
      (((bracketPiece R D (i + neg - 1) (j - pos + 2 * neg + 1)).map S.mkQ).map
        (S.mapQ S (differential R D) h)).comap (Submodule.subtype _)) := by
  classical
  let r : (EnhancedState D → R) →ₗ[R] (ReducedState D p → R) := LinearMap.funLeft R R Subtype.val
  have hr : Function.Surjective r := fun g =>
    ⟨fun x => if h : x.label (D.circleOf x.state p) = false then g ⟨x, h⟩ else 0,
      funext fun z => dif_pos z.2⟩
  have hrd : ∀ f, reducedDifferential R D p (r f) = r (differential R D f) := fun f =>
    funext (reducedDifferential_restrict R p hD f)
  have hker : LinearMap.ker r = S := by
    rw [hS]
    refine le_antisymm (fun f hf => ?_) (Submodule.span_le.2 ?_)
    · rw [pi_eq_sum_univ' f]
      refine Submodule.sum_mem _ fun x _ => ?_
      by_cases hx : x.label (D.circleOf x.state p) = true
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
      · have h0 : f x = 0 := congrFun (LinearMap.mem_ker.1 hf) ⟨x, by simpa using hx⟩
        rw [h0, zero_smul]
        exact Submodule.zero_mem _
    · rintro _ ⟨x, hx, rfl⟩
      refine LinearMap.mem_ker.2 (funext fun y => Pi.single_eq_of_ne (fun h => ?_) _)
      subst h
      exact Bool.false_ne_true (y.2.symm.trans hx)
  have h : S ≤ S.comap (differential R D) := fun f hf => by
    rw [← hker, LinearMap.mem_ker] at hf
    rw [Submodule.mem_comap, ← hker, LinearMap.mem_ker, ← hrd, hf, map_zero]
  refine ⟨h, ?_⟩
  let e : (ReducedState D p → R) ≃ₗ[R] (EnhancedState D → R) ⧸ S :=
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans (r.quotKerEquivOfSurjective hr)).symm
  have he : ∀ f, e (r f) = S.mkQ f := fun f => e.symm.injective (by
    rw [e.symm_apply_apply]
    rfl)
  have hpiece : ∀ a b g, e g ∈ (bracketPiece R D a (b + 1)).map S.mkQ ↔
      g ∈ reducedPiece R D p a b := fun a b g => by
    constructor
    · rintro ⟨f, hf, hfg⟩
      rw [← he] at hfg
      have h1 := restrict_mem_reducedPiece R p hf
      rw [add_sub_cancel_right] at h1
      exact e.injective hfg ▸ h1
    · intro hg
      obtain ⟨f, hf, rfl⟩ := exists_restrict_eq R p hg
      exact ⟨f, hf, (he f).symm⟩
  have hd : ∀ g, S.mapQ S (differential R D) h (e g) = e (reducedDifferential R D p g) :=
    fun g => by
      obtain ⟨f, rfl⟩ := hr g
      rw [he, hrd, he]
      rfl
  rw [hneg, hpos]
  refine nonempty_subquotient_equiv e (fun g => ?_) fun g => ?_
  · rw [Submodule.mem_inf, Submodule.mem_inf, hpiece, LinearMap.mem_ker, LinearMap.mem_ker, hd,
      map_eq_zero_iff e e.injective]
  · constructor
    · rintro ⟨q, hq, hqg⟩
      obtain ⟨g', rfl⟩ := e.surjective q
      exact ⟨g', (hpiece _ _ _).1 hq, e.injective ((hd g').symm.trans hqg)⟩
    · rintro ⟨g', hg', rfl⟩
      exact ⟨e g', (hpiece _ _ _).2 hg', hd g'⟩

end KhovanovB
