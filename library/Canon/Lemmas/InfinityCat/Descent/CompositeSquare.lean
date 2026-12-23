import Canon.Lemmas.InfinityCat.RelativeAdjoint.EndsUnion
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# The square of two composable cylinders

For an inner fibration `q : Y ⟶ S`, two cylinders on `T` in `Y` of which the first ends where the
second starts, both over the constant cylinder on a map `T ⟶ S`, are two sides of a square over
it whose fourth side is constant: the first cylinder is the bottom and the second the side at
time `1`, and the side at time `0` is a composite of the two.

## Main results

* `InfinityCat.exists_square_of_composable`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {T Y S : SSet.{u}}

/-- The map `Δ[1] ⊗ Δ[1] ⟶ Δ[2]` that is the identity on the bottom edge and collapses the top
edge to the vertex `2`. -/
def collapseTop : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  mapOfPair ⟨fun w => if w.1 = 0 then ⟨w.2.val, by omega⟩ else 2, by
    unfold Monotone
    decide⟩

theorem collapseTop_app_zero {d : SimplexCategoryᵒᵖ} (a t : (Δ[1] : SSet.{u}).obj d)
    (ha : ∀ l, stdSimplex.asOrderHom a l = 0) (l) :
    (stdSimplex.asOrderHom (collapseTop.app d (a, t)) l).val =
      (stdSimplex.asOrderHom t l).val := by
  change (if stdSimplex.asOrderHom a l = 0 then
    (⟨(stdSimplex.asOrderHom t l).val, _⟩ : Fin 3) else 2).val = _
  rw [if_pos (ha l)]

theorem collapseTop_app_one {d : SimplexCategoryᵒᵖ} (a t : (Δ[1] : SSet.{u}).obj d)
    (ha : ∀ l, stdSimplex.asOrderHom a l = 1) (l) :
    stdSimplex.asOrderHom (collapseTop.app d (a, t)) l = 2 := by
  change (if stdSimplex.asOrderHom a l = 0 then _ else 2) = _
  rw [if_neg (by rw [ha l]; decide)]

/-- Two composable cylinders over a constant one are the bottom and the side at time `1` of a
square over the constant one with constant top. -/
theorem exists_square_of_composable (q : Y ⟶ S) [InnerFibration q] (b : T ⟶ S)
    (W₁ W₂ : Δ[1] ⊗ T ⟶ Y) (h : endIncl 1 T ≫ W₁ = endIncl 0 T ≫ W₂)
    (h₁ : W₁ ≫ q = snd _ _ ≫ b) (h₂ : W₂ ≫ q = snd _ _ ≫ b) :
    ∃ Q : Δ[1] ⊗ (Δ[1] ⊗ T) ⟶ Y, endIncl 0 _ ≫ Q = W₁ ∧
      endIncl 1 _ ≫ Q = snd _ _ ≫ endIncl 1 T ≫ W₂ ∧
        (Δ[1] : SSet.{u}) ◁ endIncl 1 T ≫ Q = W₂ ∧ Q ≫ q = snd _ _ ≫ snd _ _ ≫ b := by
  let P₀₁ : (T ⊗ Δ[2]).Subcomplex :=
    (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).preimage (snd T Δ[2])
  let P₁₂ : (T ⊗ Δ[2]).Subcomplex :=
    (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).preimage (snd T Δ[2])
  let B₁ : T ⊗ Δ[2] ⟶ Y :=
    lift (snd _ _ ≫ stdSimplex.map (SimplexCategory.σ 1)) (fst _ _) ≫ W₁
  let B₂ : T ⊗ Δ[2] ⟶ Y :=
    lift (snd _ _ ≫ stdSimplex.map (SimplexCategory.σ 0)) (fst _ _) ≫ W₂
  obtain ⟨f, hf₁, hf₂⟩ := exists_glue P₀₁ P₁₂ ((⊥ : T.Subcomplex).unionProd Λ[2, 1]) (by
      intro d w hw
      have hw' := ((Subcomplex.mem_unionProd_iff _ _ _).1 hw).resolve_right fun hw ↦ hw.elim
      rw [← horn₂₁.sq.sup_eq] at hw'
      exact hw'.imp id id)
    (P₀₁.ι ≫ B₁) (P₁₂.ι ≫ B₂) (by
    rintro ⟨⟨m⟩⟩ ⟨t, w⟩ hw₁ hw₂
    have hw : ∀ j, w j = 1 := fun j ↦ by
      have key : ∀ i : Fin 3, i ∈ ({0, 1} : Finset (Fin 3)) → i ∈ ({1, 2} : Finset (Fin 3)) →
          i = 1 := by decide
      exact key _ ((stdSimplex.mem_face_iff _ w).1 hw₁ j) ((stdSimplex.mem_face_iff _ w).1 hw₂ j)
    refine Eq.trans ?_ ((congrArg (fun φ : T ⟶ Y => φ.app _ t) h).trans ?_)
    · refine congrArg (W₁.app _) (Prod.ext (stdSimplex.ext _ _ fun j => ?_) rfl)
      change Fin.predAbove 1 (w j) = 1
      rw [hw j]
      rfl
    · refine congrArg (W₂.app _) (Prod.ext (stdSimplex.ext _ _ fun j => ?_) rfl)
      change (0 : Fin 2) = Fin.predAbove 0 (w j)
      rw [hw j]
      rfl)
  have : HasLiftingProperty ((⊥ : T.Subcomplex).unionProd
      (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex)).ι q :=
    innerAnodyneExtensions_unionProd_ι (⊥ : T.Subcomplex) _
      (innerAnodyneExtensions.horn_ι (by decide) (by decide)) _ (mem_innerFibrations q)
  have hmem : ∀ {d} (w : (T ⊗ Δ[2] : SSet.{u}).obj d),
      w ∈ ((⊥ : T.Subcomplex).unionProd Λ[2, 1]).obj d → w ∈ (P₀₁ ⊔ P₁₂).obj d := by
    intro d w hw
    have hw' := ((Subcomplex.mem_unionProd_iff _ _ _).1 hw).resolve_right fun hw ↦ hw.elim
    rw [← horn₂₁.sq.sup_eq] at hw'
    exact hw'.imp id id
  have sq : CommSq f ((⊥ : T.Subcomplex).unionProd Λ[2, 1]).ι q (fst _ _ ≫ b) := ⟨by
    ext d ⟨w, hw⟩
    rcases hmem w hw with hw' | hw'
    · exact (congrArg (q.app d) (hf₁ d w hw hw')).trans
        (congrArg (fun φ : Δ[1] ⊗ T ⟶ S => φ.app d
          ((lift (snd _ _ ≫ stdSimplex.map (SimplexCategory.σ 1)) (fst _ _)).app d w)) h₁)
    · exact (congrArg (q.app d) (hf₂ d w hw hw')).trans
        (congrArg (fun φ : Δ[1] ⊗ T ⟶ S => φ.app d
          ((lift (snd _ _ ≫ stdSimplex.map (SimplexCategory.σ 0)) (fst _ _)).app d w)) h₂)⟩
  have hlift : ∀ d (w : (T ⊗ Δ[2] : SSet.{u}).obj d)
      (hw : w ∈ ((⊥ : T.Subcomplex).unionProd Λ[2, 1]).obj d),
      sq.lift.app d w = f.app d ⟨w, hw⟩ := fun d w hw =>
    congrArg (fun φ : (((⊥ : T.Subcomplex).unionProd Λ[2, 1]) : SSet.{u}) ⟶ Y => φ.app d ⟨w, hw⟩)
      sq.fac_left
  let Q : Δ[1] ⊗ (Δ[1] ⊗ T) ⟶ Y :=
    lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ collapseTop) ≫ sq.lift
  have hface₀₁ : ∀ (w : Fin 3) , w.val ≤ 1 → w ∈ ({0, 1} : Finset (Fin 3)) := by decide
  have hface₁₂ : ∀ (w : Fin 3) , 1 ≤ w.val → w ∈ ({1, 2} : Finset (Fin 3)) := by decide
  have hQ₂ : ∀ d (a t : (Δ[1] : SSet.{u}).obj d) (x : T.obj d),
      (∀ l, 1 ≤ (stdSimplex.asOrderHom (collapseTop.app d (a, t)) l).val) →
      Q.app d (a, (t, x)) = B₂.app d (x, collapseTop.app d (a, t)) := by
    intro d a t x hw
    induction d using Opposite.rec with | _ m =>
    induction m using SimplexCategory.rec with | _ m =>
    have h' : collapseTop.app _ (a, t) ∈
        (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj _ :=
      (stdSimplex.mem_face_iff _ _).2 fun l => hface₁₂ _ (hw l)
    have hmem' : (x, collapseTop.app _ (a, t)) ∈
        ((⊥ : T.Subcomplex).unionProd Λ[2, 1]).obj (op ⦋m⦌) :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (horn₂₁.sq.le₃₄ _ h'))
    exact (hlift _ _ hmem').trans (hf₂ _ _ hmem' h')
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · ext d ⟨t, x⟩
    induction d using Opposite.rec with | _ m =>
    induction m using SimplexCategory.rec with | _ m =>
    have hv : ∀ l, (stdSimplex.asOrderHom (collapseTop.app _ (endSimplex (op ⦋m⦌) 0, t)) l).val =
        (stdSimplex.asOrderHom t l).val := collapseTop_app_zero _ t fun l => rfl
    have h' : collapseTop.app _ (endSimplex (op ⦋m⦌) 0, t) ∈
        (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).obj _ :=
      (stdSimplex.mem_face_iff _ _).2 fun l => hface₀₁ _ (by
        refine le_of_eq_of_le (hv l) ?_
        exact Nat.lt_succ_iff.1 (stdSimplex.asOrderHom t l).isLt)
    have hmem' : (x, collapseTop.app _ (endSimplex (op ⦋m⦌) 0, t)) ∈
        ((⊥ : T.Subcomplex).unionProd Λ[2, 1]).obj (op ⦋m⦌) :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (horn₂₁.sq.le₂₄ _ h'))
    refine ((hlift _ _ hmem').trans (hf₁ _ _ hmem' h')).trans ?_
    refine congrArg (W₁.app _) (Prod.ext (stdSimplex.ext _ _ fun l => ?_) rfl)
    change
        Fin.predAbove 1 (stdSimplex.asOrderHom (collapseTop.app _ (endSimplex (op ⦋m⦌) 0, t)) l) =
      stdSimplex.asOrderHom t l
    have hkey : ∀ (i : Fin 3) (j : Fin 2), i.val = j.val → Fin.predAbove 1 i = j := by decide
    exact hkey _ _ (hv l)
  · ext d ⟨t, x⟩
    induction d using Opposite.rec with | _ m =>
    induction m using SimplexCategory.rec with | _ m =>
    have hw : ∀ l, stdSimplex.asOrderHom (collapseTop.app _ (endSimplex (op ⦋m⦌) 1, t)) l = 2 :=
      collapseTop_app_one _ t fun l => rfl
    refine (hQ₂ _ _ t x fun l => le_of_le_of_eq (by decide : 1 ≤ (2 : Fin 3).val)
        (congrArg Fin.val (hw l)).symm).trans ?_
    refine congrArg (W₂.app _) (Prod.ext (stdSimplex.ext _ _ fun l => ?_) rfl)
    change Fin.predAbove 0
      (stdSimplex.asOrderHom (collapseTop.app _ (endSimplex (op ⦋m⦌) 1, t)) l) = 1
    rw [hw l]
    rfl
  · ext d ⟨a, x⟩
    induction d using Opposite.rec with | _ m =>
    induction m using SimplexCategory.rec with | _ m =>
    have hw : ∀ l, stdSimplex.asOrderHom (collapseTop.app _ (a, endSimplex (op ⦋m⦌) 1)) l =
        if stdSimplex.asOrderHom a l = 0 then 1 else 2 := fun l => rfl
    have hkey : ∀ i : Fin 2, 1 ≤ (if i = 0 then 1 else 2 : Fin 3).val ∧
        Fin.predAbove 0 (if i = 0 then 1 else 2 : Fin 3) = i := by decide
    refine (hQ₂ _ a _ x fun l =>
      le_of_le_of_eq (hkey _).1 (congrArg Fin.val (hw l)).symm).trans ?_
    refine congrArg (W₂.app _) (Prod.ext (stdSimplex.ext _ _ fun l => ?_) rfl)
    change Fin.predAbove 0
        (stdSimplex.asOrderHom (collapseTop.app _ (a, endSimplex (op ⦋m⦌) 1)) l) =
      stdSimplex.asOrderHom a l
    rw [hw l]
    exact (hkey _).2
  · simp only [Q, Category.assoc, sq.fac_right, lift_fst_assoc]

end InfinityCat
