import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.EquivFin

/-!
# Attaching cells to subcomplexes

A map `Φ : Q ⟶ W` that is injective outside the preimage of a subcomplex `S` gives a pushout
square exhibiting `S ⊔ range Φ` as obtained from `S` by attaching `Q`. For a nondegenerate
simplex outside `S` all of whose proper faces lie in `S` this attaches one cell, and a finite
simplicial set is reached from any subcomplex by finitely many such steps.

## Main results

* `SSet.Subcomplex.isPushout_preimage_sup_range`: the pushout square.
* `SSet.Subcomplex.induction_cells`: induction downwards over the subcomplexes of a finite
  simplicial set, one cell at a time.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

namespace SSet.Subcomplex

variable {W Q : SSet.{u}} (S : W.Subcomplex) (Φ : Q ⟶ W)

/-- The map from the preimage of a subcomplex to the subcomplex. -/
noncomputable def fromPreimage' : (S.preimage Φ : SSet.{u}) ⟶ (S : SSet.{u}) :=
  lift ((S.preimage Φ).ι ≫ Φ) (by rintro m _ ⟨y, rfl⟩; exact y.2)

/-- The map from `Q` to `S ⊔ range Φ`. -/
noncomputable def toSupRange : Q ⟶ ((S ⊔ range Φ : W.Subcomplex) : SSet.{u}) :=
  lift Φ le_sup_right

/-- `S ⊔ range Φ` is obtained from `S` by attaching `Q` along the preimage of `S`, when `Φ` is
injective outside that preimage. -/
theorem isPushout_preimage_sup_range
    (hΦ : ∀ m (y y' : Q.obj m), Φ.app m y ∉ S.obj m → Φ.app m y = Φ.app m y' → y = y') :
    IsPushout (fromPreimage' S Φ) (S.preimage Φ).ι (homOfLE (le_sup_left : S ≤ S ⊔ range Φ))
      (toSupRange S Φ) where
  w := rfl
  isColimit' := ⟨evaluationJointlyReflectsColimits _ (fun n ↦ by
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
    refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_
    · rw [Types.isPullback_iff]
      refine ⟨rfl, fun x₁ x₂ ⟨_, h⟩ ↦ Subtype.ext h, fun ⟨x, hx⟩ y h ↦ ?_⟩
      have hxy : x = Φ.app n y := congrArg Subtype.val h
      subst hxy
      exact ⟨⟨y, hx⟩, rfl, rfl⟩
    · rw [Set.eq_univ_iff_forall]
      rintro ⟨z, hz⟩
      obtain hz | ⟨y, rfl⟩ := hz
      · exact Or.inl ⟨⟨z, hz⟩, rfl⟩
      · exact Or.inr ⟨y, rfl⟩
    · intro y y' hy _ h
      refine hΦ n y y' (fun hmem ↦ hy ⟨⟨y, hmem⟩, rfl⟩) (congrArg Subtype.val h))⟩

/-- A finite simplicial set is reached from each of its subcomplexes by attaching finitely many
cells: a property of subcomplexes holds of all of them if it holds of the whole and passes from
`S ⊔ ofSimplex x` to `S`, for a nondegenerate simplex `x` outside `S` with proper faces in `S`. -/
theorem induction_cells [W.Finite] {P : W.Subcomplex → Prop} (htop : P ⊤)
    (hstep : ∀ (S : W.Subcomplex) (d : ℕ) (x : W _⦋d⦌),
      S.preimage (yonedaEquiv.symm x) = ∂Δ[d] →
      (∀ m (y y' : (Δ[d] : SSet.{u}).obj m), (yonedaEquiv.symm x).app m y ∉ S.obj m →
        (yonedaEquiv.symm x).app m y = (yonedaEquiv.symm x).app m y' → y = y') →
      P (S ⊔ range (yonedaEquiv.symm x)) → P S)
    (S : W.Subcomplex) : P S := by
  classical
  suffices ∀ (k : ℕ) (S : W.Subcomplex), Nat.card {z : W.N // z.simplex ∉ S.obj _} ≤ k → P S from
    this _ S le_rfl
  intro k
  induction k with
  | zero =>
    intro S hS
    have : S = ⊤ := by
      rw [eq_top_iff_contains_nonDegenerate]
      intro n y hy
      by_contra hn
      have : IsEmpty {z : W.N // z.simplex ∉ S.obj _} :=
        Finite.card_eq_zero_iff.1 (Nat.le_zero.1 hS)
      exact this.false ⟨N.mk y hy, hn⟩
    exact this ▸ htop
  | succ k ih =>
    intro S hS
    by_cases hne : ∀ z : W.N, z.simplex ∈ S.obj _
    · refine ih S ((Nat.le_of_eq ?_).trans (Nat.zero_le k))
      exact Finite.card_eq_zero_iff.2 ⟨fun z ↦ z.2 (hne z.1)⟩
    push Not at hne
    have hd : ∃ d, ∃ x : W.nonDegenerate d, x.1 ∉ S.obj (op ⦋d⦌) := by
      obtain ⟨z, hz⟩ := hne
      exact ⟨z.dim, ⟨z.simplex, z.nonDegenerate⟩, hz⟩
    obtain ⟨x, hx⟩ := Nat.find_spec hd
    have hfaces : ∀ {m : ℕ} (f : ⦋m⦌ ⟶ ⦋Nat.find hd⦌), ¬ Epi f → W.map f.op x.1 ∈ S.obj _ := by
      intro m f hf
      obtain ⟨m', g, hg, y, hy⟩ := W.exists_nonDegenerate (W.map f.op x.1)
      rw [hy]
      refine S.map g.op ?_
      by_contra hyS
      have h := Nat.find_min' hd ⟨y, hyS⟩
      obtain ⟨⟨s⟩⟩ := isSplitEpi_of_epi g
      have hy' : W.map (s.section_ ≫ f).op x.1 = y.1 := by
        rw [op_comp, Functor.map_comp_apply, hy, ← Functor.map_comp_apply, ← op_comp, s.id, op_id,
          Functor.map_id_apply]
      have hm : Mono (s.section_ ≫ f) := W.mono_of_nonDegenerate y _ x.1 hy'
      have he : m' = Nat.find hd := le_antisymm (SimplexCategory.len_le_of_mono (s.section_ ≫ f)) h
      subst he
      have : Epi (s.section_ ≫ f) := by
        rw [SimplexCategory.eq_id_of_mono (s.section_ ≫ f)]
        infer_instance
      exact hf (epi_of_epi s.section_ f)
    have happ : ∀ {m : SimplexCategoryᵒᵖ} (y : (Δ[Nat.find hd] : SSet.{u}).obj m),
        (yonedaEquiv.symm x.1).app m y = W.map (stdSimplex.objEquiv y).op x.1 := fun _ ↦ rfl
    refine hstep S (Nat.find hd) x.1 ?_ ?_ (ih _ ?_)
    · ext ⟨m⟩ y
      induction m using SimplexCategory.rec with | _ m
      change (yonedaEquiv.symm x.1).app _ y ∈ S.obj _ ↔ _
      obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective y
      have hb : stdSimplex.objEquiv.symm f ∈ (∂Δ[Nat.find hd] : (Δ[_] : SSet.{u}).Subcomplex).obj _
          ↔ ¬ Epi f := by
        rw [SimplexCategory.epi_iff_surjective]
        rfl
      rw [hb, happ, Equiv.apply_symm_apply]
      refine ⟨fun hfS hf ↦ hx ?_, hfaces f⟩
      obtain ⟨⟨s⟩⟩ := isSplitEpi_of_epi f
      have := Set.mem_preimage.1 (S.map s.section_.op hfS)
      change W.map s.section_.op (W.map f.op x.1) ∈ _ at this
      rwa [← Functor.map_comp_apply, ← op_comp, s.id, op_id, Functor.map_id_apply] at this
    · rintro ⟨m⟩ y y' hy h
      induction m using SimplexCategory.rec with | _ m
      rw [happ] at hy
      rw [happ, happ] at h
      have : Epi (stdSimplex.objEquiv y) := not_not.1 fun hh ↦ hy (hfaces _ hh)
      exact stdSimplex.objEquiv.injective
        (W.unique_nonDegenerate_map _ _ x rfl _ x h)
    · have hlt : Nat.card {z : W.N // z.simplex ∉ (S ⊔ range (yonedaEquiv.symm x.1)).obj _} <
          Nat.card {z : W.N // z.simplex ∉ S.obj _} := by
        have := Fintype.ofFinite {z : W.N // z.simplex ∉ S.obj _}
        have := Fintype.ofFinite
          {z : W.N // z.simplex ∉ (S ⊔ range (yonedaEquiv.symm x.1)).obj _}
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        refine Fintype.card_lt_of_injective_of_notMem (b := ⟨N.mk x.1 x.2, hx⟩)
          (fun z ↦ ⟨z.1, fun hz ↦ z.2 (le_sup_left (a := S) _ hz)⟩)
          (fun a b h ↦ Subtype.ext (congrArg (fun w ↦ w.1) h)) ?_
        rintro ⟨z, hz⟩
        refine z.2 ?_
        have := congrArg Subtype.val hz
        change z.1 = N.mk x.1 x.2 at this
        rw [this]
        exact le_sup_right (a := S) _ ⟨stdSimplex.objEquiv.symm (𝟙 _),
          yonedaEquiv_symm_app_id x.1⟩
      omega

end SSet.Subcomplex
