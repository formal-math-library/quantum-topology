import Canon.Lemmas.FurtherTheory.RelativeTensor.RightSegal
import Canon.Lemmas.FurtherTheory.StableRelativeTensor.LevelColimits

/-!
# Families that vary in one entry

Let all entries but one of a family over `[n]` be essentially constant, in an infinity-category
tensored over `A`, and let the other one preserve small colimits. The values of the family at the
vertices of `[n]`, which are products of entries, then preserve small colimits or are essentially
constant, according to whether the varying entry takes part.

## Main definitions

* `InfinityCat.BarExistence.VariesWhen`: functors that preserve small colimits if a condition holds,
  and are essentially constant if not.

## Main results

* `InfinityCat.BarExistence.variesWhen_leftVertex`,
  `InfinityCat.BarExistence.variesWhen_rightVertex`: the vertices of a family.
* `InfinityCat.BarExistence.variesWhen_interval`: the products of successive scalars.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  FoundationalLemmas.MonoidalTensor FurtherTheory.StableRelativeTensor

namespace InfinityCat.BarExistence

section Functors

variable {K X Y Z : SSet.{u}} {P P' Q : Prop}

/-- A functor that preserves small colimits if `P` holds, and is essentially constant if not. -/
def VariesWhen (P : Prop) (y : K ⟶ Y) : Prop :=
  (P → SSet.PreservesSmallColimits.{w} y) ∧ (¬ P → IsEssentiallyConstant y)

theorem VariesWhen.congr [Quasicategory Y] {y y' : K ⟶ Y} (h : VariesWhen.{w} P y)
    (e : AreNaturallyEquivalent y' y) (hP : P' ↔ P) : VariesWhen.{w} P' y' :=
  ⟨fun hP' => (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent e).2
    (h.1 (hP.1 hP')), fun hP' => (h.2 fun h => hP' (hP.2 h)).congr e⟩

/-- Functors with naturally equivalent composites, after a family. -/
theorem VariesWhen.comp_congr {X' : SSet.{u}} [Quasicategory Z] {j : K ⟶ X} {f : X ⟶ Y} {v : Y ⟶ Z}
    (h : VariesWhen.{w} P ((j ≫ f) ≫ v)) {t : X ⟶ X'} {y : X' ⟶ Z}
    (e : AreNaturallyEquivalent (t ≫ y) (f ≫ v)) (hP : P' ↔ P) :
    VariesWhen.{w} P' ((j ≫ t) ≫ y) := by
  rw [Category.assoc] at h ⊢
  exact h.congr (e.comp_left j) hP

/-- A functor of two variables that preserves colimits in each of them, at two functors that do not
both vary. -/
theorem VariesWhen.lift_comp [Quasicategory Z] {f : K ⟶ X} {g : K ⟶ Y} (hf : VariesWhen.{w} P f)
    (hg : VariesWhen.{w} Q g) (hPQ : ¬ (P ∧ Q)) {H : X ⊗ Y ⟶ Z}
    (hH : PreservesColimitsInEachVariable.{w} H) : VariesWhen.{w} (P ∨ Q) (lift f g ≫ H) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain h | h := h
    · exact preservesSmallColimits_lift_comp_left hH (hf.1 h) (hg.2 fun hQ => hPQ ⟨h, hQ⟩)
    · exact preservesSmallColimits_lift_comp_right hH (hf.2 fun hP => hPQ ⟨hP, h⟩) (hg.1 h)
  · exact (hf.2 fun hP => h (Or.inl hP)).lift_comp (hg.2 fun hQ => h (Or.inr hQ)) H

end Functors

variable {A Q K : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {s : Q ⟶ A}

/-- Acting with the scalar of one cell. -/
theorem areNaturallyEquivalent_vertex_step (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration (s ≫ p))
    (hs : ∀ e : Q _⦋1⦌, IsCoCartesianEdge (s ≫ p) e → IsCoCartesianEdge p (s.app _ e))
    {a b : Fin 2} {F D : (fibre (s ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) ⟶
      tensoredUnderlying p s} (hF : IsAssociatedFunctor (s ≫ p) (vertexEdge 1 a) F)
    (hD : IsAssociatedFunctor (s ≫ p) (vertexEdge 1 b) D)
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p s : SSet.{u}) ⟶
      (tensoredUnderlying p s : SSet.{u})}
    (hT : AreNaturallyEquivalent D (lift (scalarsMap p s 1) F ≫ T)) {n : ℕ} (k : Fin n)
    {i i' : Fin (n + 1)}
    (hi : SimplexCategory.const ⦋0⦌ ⦋1⦌ a ≫ SimplexCategory.mkOfSucc k =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
    (hi' : SimplexCategory.const ⦋0⦌ ⦋1⦌ b ≫ SimplexCategory.mkOfSucc k =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ i')
    {V V' : (fibre (s ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p s}
    (hV : IsAssociatedFunctor (s ≫ p) (vertexEdge n i) V)
    (hV' : IsAssociatedFunctor (s ≫ p) (vertexEdge n i') V')
    {c : (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ deltaUnderlying 1 p}
    (hc : IsAssociatedFunctor p (cellEdgeAt n k) c) :
    AreNaturallyEquivalent V' (lift (scalarsMap p s n ≫ c) V ≫ T) := by
  have := hp.1
  have := hq.1
  obtain ⟨W, hW⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
    (NDelta.edgeOf.{u} (SimplexCategory.mkOfSucc k))
  have e₁ : AreNaturallyEquivalent (W ≫ D) V' := areNaturallyEquivalent_edgeOf_comp hq hW hD hi' hV'
  have e₂ : AreNaturallyEquivalent (W ≫ F) V := areNaturallyEquivalent_edgeOf_comp hq hW hF hi hV
  have e₃ := IsAssociatedFunctor.areNaturallyEquivalent_fibreMap hp s rfl hs
    (f := NDelta.edgeOf.{u} (SimplexCategory.mkOfSucc k)) hW (G' := c) hc
  have e₄ : AreNaturallyEquivalent (W ≫ lift (scalarsMap p s 1) F ≫ T)
      (lift (scalarsMap p s n ≫ c) V ≫ T) := by
    refine (congrArg (fun φ => AreNaturallyEquivalent φ _) ?_).mpr
      ((InfinityCat.Operators.areNaturallyEquivalent_lift
        (@AreNaturallyEquivalent.symm _ _ (InfinityCat.quasicategory_fibre p _) _ _ e₃)
        e₂).comp_right T)
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun φ => φ ≫ T) (comp_lift _ _ _))
  exact e₁.symm.trans ((hT.comp_left W).trans e₄)

/-- **The vertices of a family of a left tensored infinity-category.** If the entry `e` varies,
where the scalars are the entries from `1` on and the marked entry is the last, then the vertex `k`
varies exactly when `k < e`. -/
theorem variesWhen_leftVertex (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration (s ≫ p))
    (hs : ∀ e : Q _⦋1⦌, IsCoCartesianEdge (s ≫ p) e → IsCoCartesianEdge p (s.app _ e))
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p s : SSet.{u}) ⟶
      (tensoredUnderlying p s : SSet.{u})} (hT : IsActionFunctor p s T)
    (hTc : PreservesColimitsInEachVariable.{w} T) {n : ℕ}
    (j : K ⟶ fibre (s ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) {e : ℕ} (he : e ≤ n + 1)
    {c : Fin n → ((fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ deltaUnderlying 1 p)}
    (hc : ∀ i, IsAssociatedFunctor p (cellEdgeAt n i) (c i))
    (hx : ∀ i : Fin n, VariesWhen.{w} (e = i + 1) (j ≫ scalarsMap p s n ≫ c i))
    {L : (fibre (s ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p s}
    (hL : IsAssociatedFunctor (s ≫ p) (vertexEdge n (Fin.last n)) L)
    (hz : VariesWhen.{w} (e = n + 1) (j ≫ L)) (k : Fin (n + 1)) :
    ∀ {V : (fibre (s ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p s},
      IsAssociatedFunctor (s ≫ p) (vertexEdge n k) V → VariesWhen.{w} ((k : ℕ) < e) (j ≫ V) := by
  have := hq.1
  have : Quasicategory (tensoredUnderlying p s : SSet.{u}) := quasicategory_fibre (s ≫ p) _
  obtain ⟨F, D, hF, hD, hT⟩ := hT
  rw [← FurtherTheory.RightTensored.edgeOf_δ_zero] at hF
  rw [← FurtherTheory.RightTensored.edgeOf_δ_one] at hD
  induction k using Fin.reverseInduction with
  | last =>
    exact fun hV => hz.congr ((IsAssociatedFunctor.areNaturallyEquivalent hq rfl hV hL).comp_left j)
      (by rw [Fin.val_last]; omega)
  | cast k ih =>
    intro V hV
    obtain ⟨V', hV'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
      (vertexEdge.{u} n k.succ)
    have h := (areNaturallyEquivalent_vertex_step hp hq hs hF hD hT k
      (by ext x : 3; rfl) (by ext x : 3; rfl) hV' hV (hc k)).comp_left j
    rw [← Category.assoc j, comp_lift] at h
    refine ((hx k).lift_comp (ih hV') ?_ hTc).congr h ?_ <;>
      simp only [Fin.val_succ, Fin.val_castSucc] <;> omega

/-- **The vertices of a family of a right tensored infinity-category.** If the entry `e` varies,
where the marked entry is the entry `0` and the scalars are the next ones, then the vertex `k`
varies exactly when `e ≤ k`. -/
theorem variesWhen_rightVertex (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration (s ≫ p))
    (hs : ∀ e : Q _⦋1⦌, IsCoCartesianEdge (s ≫ p) e → IsCoCartesianEdge p (s.app _ e))
    {F D : (fibre (s ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) ⟶
      tensoredUnderlying p s} (hF : IsAssociatedFunctor (s ≫ p) (vertexEdge 1 0) F)
    (hD : IsAssociatedFunctor (s ≫ p) (vertexEdge 1 1) D)
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p s : SSet.{u}) ⟶
      (tensoredUnderlying p s : SSet.{u})}
    (hT : AreNaturallyEquivalent D (lift (scalarsMap p s 1) F ≫ T))
    (hTc : PreservesColimitsInEachVariable.{w} T) {n : ℕ}
    (j : K ⟶ fibre (s ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) {e : ℕ}
    {c : Fin n → ((fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ deltaUnderlying 1 p)}
    (hc : ∀ i, IsAssociatedFunctor p (cellEdgeAt n i) (c i))
    (hx : ∀ i : Fin n, VariesWhen.{w} (e = i + 1) (j ≫ scalarsMap p s n ≫ c i))
    {R : (fibre (s ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p s}
    (hR : IsAssociatedFunctor (s ≫ p) (vertexEdge n 0) R) (hz : VariesWhen.{w} (e = 0) (j ≫ R))
    (k : Fin (n + 1)) :
    ∀ {V : (fibre (s ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p s},
      IsAssociatedFunctor (s ≫ p) (vertexEdge n k) V → VariesWhen.{w} (e ≤ k) (j ≫ V) := by
  have := hq.1
  have : Quasicategory (tensoredUnderlying p s : SSet.{u}) := quasicategory_fibre (s ≫ p) _
  induction k using Fin.induction with
  | zero =>
    exact fun hV => hz.congr ((IsAssociatedFunctor.areNaturallyEquivalent hq rfl hV hR).comp_left j)
      (by rw [Fin.val_zero]; omega)
  | succ k ih =>
    intro V hV
    obtain ⟨V', hV'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
      (vertexEdge.{u} n k.castSucc)
    have h := (areNaturallyEquivalent_vertex_step hp hq hs hF hD hT k
      (by ext x : 3; rfl) (by ext x : 3; rfl) hV' hV (hc k)).comp_left j
    rw [← Category.assoc j, comp_lift] at h
    refine ((hx k).lift_comp (ih hV') ?_ hTc).congr h ?_ <;>
      simp only [Fin.val_succ, Fin.val_castSucc] <;> omega

/-- A product of no scalars is essentially constant. -/
theorem isEssentiallyConstant_of_refl (hp : IsDeltaMonoidal 1 p) {n : ℕ}
    (j : K ⟶ fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) (a : Fin (n + 1))
    {E : (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ deltaUnderlying 1 p}
    (hE : IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.mkOfLe a a le_rfl)) E) :
    IsEssentiallyConstant (j ≫ E) := by
  have hc := hp.isCoCartesianFibration
  have := hc.1
  have : Quasicategory (deltaUnderlying 1 p : SSet.{u}) := quasicategory_fibre p _
  obtain ⟨U, hU⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc (vertexEdge.{u} n a)
  obtain ⟨W, hW⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOf.{u} (SimplexCategory.σ (0 : Fin 1)))
  have e : AreNaturallyEquivalent (U ≫ W) E := areNaturallyEquivalent_edgeOf_comp hc hU hW
    (by ext x : 3; fin_cases x <;> rfl) hE
  obtain ⟨F, -, -, -, G, -⟩ := hp.segal fun _ => ⦋0⦌
  have : IsEmpty (DeltaN.Cell fun _ : Fin 1 => ⦋0⦌) := ⟨fun c => (c 0).elim0⟩
  let y : (fibre p (NDelta.pt fun _ : Fin 1 => ⦋0⦌) : SSet.{u}) _⦋0⦌ :=
    SSet.yonedaEquiv (Pi.lift (fun c => isEmptyElim c) ≫ G : Δ[0] ⟶ _)
  have h := (areNaturallyEquivalent_to_pt_zero hp (j ≫ U) (SSet.const y)).comp_right W
  rw [Category.assoc, SSet.const_comp] at h
  exact ⟨_, (e.comp_left j).symm.trans h⟩

/-- **Products of successive scalars.** If the entry `e` varies, where the scalars are the entries
from `1` on, then the product of those between the vertices `a` and `b` varies exactly when
`a < e ≤ b`. -/
theorem variesWhen_interval
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
      (deltaUnderlying 1 p : SSet.{u})} (hT : IsMonoidalProduct p T)
    (hTc : PreservesColimitsInEachVariable.{w} T) {n : ℕ}
    (j : K ⟶ fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) {e : ℕ}
    {c : Fin n → ((fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ deltaUnderlying 1 p)}
    (hc : ∀ i, IsAssociatedFunctor p (cellEdgeAt n i) (c i))
    (hx : ∀ i : Fin n, VariesWhen.{w} (e = i + 1) (j ≫ c i)) (a b : Fin (n + 1)) :
    ∀ (h : a ≤ b) {E : (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ deltaUnderlying 1 p},
      IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.mkOfLe a b h)) E →
        VariesWhen.{w} ((a : ℕ) < e ∧ e ≤ b) (j ≫ E) := by
  obtain ⟨hp, F₀, F₁, D, G, hF₀, hF₁, hD, hη, -, hGT⟩ := hT
  have hp' := hp.isCoCartesianFibration
  have := hp'.1
  have : Quasicategory (deltaUnderlying 1 p : SSet.{u}) := quasicategory_fibre p _
  have hrefl : ∀ (b : Fin (n + 1)) (h : a ≤ b) (_ : a = b)
      {E : (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ deltaUnderlying 1 p},
      IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.mkOfLe a b h)) E →
        VariesWhen.{w} ((a : ℕ) < e ∧ e ≤ b) (j ≫ E) := by
    rintro b h rfl E hE
    exact ⟨fun h => by omega, fun _ => isEssentiallyConstant_of_refl hp j a hE⟩
  induction b using Fin.induction with
  | zero => exact fun h => hrefl 0 h (le_antisymm h (Fin.zero_le _))
  | succ b ih =>
    intro h E hE
    obtain h' | h' := h.eq_or_lt
    · exact hrefl _ h h' hE
    have hb : a ≤ b.castSucc := Fin.le_castSucc_iff.2 h'
    obtain ⟨W, hW⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp'
      (NDelta.edgeOf.{u} (SimplexCategory.mkOfLeComp a b.castSucc b.succ hb b.castSucc_le_succ))
    obtain ⟨E', hE'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp'
      (NDelta.edgeOf.{u} (SimplexCategory.mkOfLe a b.castSucc hb))
    have e₀ : AreNaturallyEquivalent (W ≫ F₀) E' := areNaturallyEquivalent_edgeOf_comp hp'
      (ψ := SimplexCategory.mkOfSucc 0) hW hF₀ (by ext x : 3; fin_cases x <;> rfl) hE'
    have e₁ : AreNaturallyEquivalent (W ≫ F₁) (c b) := areNaturallyEquivalent_edgeOf_comp hp'
      (ψ := SimplexCategory.mkOfSucc 1) (χ := SimplexCategory.mkOfSucc b) hW hF₁
      (by ext x : 3; fin_cases x <;> rfl) (hc b)
    have e₂ : AreNaturallyEquivalent (W ≫ D) E := areNaturallyEquivalent_edgeOf_comp hp' hW hD
      (by ext x : 3; fin_cases x <;> rfl) hE
    have e₃ : AreNaturallyEquivalent D (lift F₀ F₁ ≫ T) := by
      have h := hη.comp_right D
      rw [Category.id_comp, Category.assoc] at h
      exact h.trans (hGT.comp_left _)
    have e₄ := (e₂.symm.trans (e₃.comp_left W)).comp_left j
    have e₅ := (InfinityCat.Operators.areNaturallyEquivalent_lift (e₀.comp_left j)
      (e₁.comp_left j)).comp_right T
    rw [← Category.assoc W, ← Category.assoc j, comp_lift, comp_lift] at e₄
    refine ((ih hb hE').lift_comp (hx b) ?_ hTc).congr (e₄.trans e₅) ?_ <;>
      simp only [Fin.val_succ, Fin.val_castSucc] <;>
      have := Fin.lt_def.1 h' <;> rw [Fin.val_succ] at this <;> omega

end InfinityCat.BarExistence
