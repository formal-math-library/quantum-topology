import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitIdle
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitVectors
import Canon.Lemmas.LatticeConjectures.Modular.LoopNetwork

/-!
# The net of a curve in the junctions of its visits

In the frames of plain junctions at the exits and entries of the visits the net of a curve is a
sum over a junction at the entry and one at the exit of each visit: at an edge the coefficient of
the link between the vectors of the two darts, at a vertex the ordered product of the amplitudes
of its visits.

## Main results

* `LatticeConjectures.Modular.sum_siteProduct_eq_siteTensor`: one vertex.
* `LatticeConjectures.Modular.netOperator_eq_sum_timeVec`: the net.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB LatticeConjectures.Modular

universe u w

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- Vectors that differ by equal labels in front give one matrix. -/
theorem SplitFamily.frameMatrix_congr {Zr Z₁ Z₂ : T.Obj} (ν : SplitFamily Zr Z₁ Z₂) (out : Bool)
    {tr t₁ t₂ tr' t₁' t₂' : M → M} {vr : ∀ a, simpleObj T (tr a) ⟶ Zr ⊗ simpleObj T a}
    {v₁ : ∀ a, simpleObj T (t₁ a) ⟶ Z₁ ⊗ simpleObj T a}
    {v₂ : ∀ a, simpleObj T (t₂ a) ⟶ Z₂ ⊗ simpleObj T a}
    {vr' : ∀ a, simpleObj T (tr' a) ⟶ Zr ⊗ simpleObj T a}
    {v₁' : ∀ a, simpleObj T (t₁' a) ⟶ Z₁ ⊗ simpleObj T a}
    {v₂' : ∀ a, simpleObj T (t₂' a) ⟶ Z₂ ⊗ simpleObj T a}
    (hr : ∀ a, ∃ h : tr a = tr' a, vr a = eqToHom (congrArg (simpleObj T) h) ≫ vr' a)
    (h₁ : ∀ a, ∃ h : t₁ a = t₁' a, v₁ a = eqToHom (congrArg (simpleObj T) h) ≫ v₁' a)
    (h₂ : ∀ a, ∃ h : t₂ a = t₂' a, v₂ a = eqToHom (congrArg (simpleObj T) h) ≫ v₂' a) :
    ν.frameMatrix out vr v₁ v₂ = ν.frameMatrix out vr' v₁' v₂' := by
  choose er hr using hr
  choose e₁ h₁ using h₁
  choose e₂ h₂ using h₂
  obtain rfl : tr = tr' := funext er
  obtain rfl : t₁ = t₁' := funext e₁
  obtain rfl : t₂ = t₂' := funext e₂
  obtain rfl : vr = vr' := funext fun a => (hr a).trans (by simp)
  obtain rfl : v₁ = v₁' := funext fun a => (h₁ a).trans (by simp)
  obtain rfl : v₂ = v₂' := funext fun a => (h₂ a).trans (by simp)
  rfl

/-- A scalar between two vectors behind a change of bundles. -/
theorem scalarOf_conj {t t' t₀ t₀' a : M} {X X' P P' : T.Obj}
    (v : simpleObj T t ⟶ X ⊗ simpleObj T a) (v' : simpleObj T t' ⟶ X' ⊗ simpleObj T a)
    (g : simpleObj T t₀ ⟶ P ⊗ simpleObj T a) (g' : simpleObj T t₀' ⟶ P' ⊗ simpleObj T a)
    (s : X ≅ P) (s' : X' ≅ P') (hs : adjointHom s'.hom = s'.inv) (f : X ⟶ X') (h : t = t₀)
    (h' : t' = t₀') (hv : v ≫ s.hom ▷ simpleObj T a = eqToHom (congrArg (simpleObj T) h) ≫ g)
    (hv' : v' ≫ s'.hom ▷ simpleObj T a = eqToHom (congrArg (simpleObj T) h') ≫ g') :
    scalarOf (v ≫ f ▷ simpleObj T a ≫ adjointHom v') =
      scalarOf (g ≫ (s.inv ≫ f ≫ s'.hom) ▷ simpleObj T a ≫ adjointHom g') := by
  subst h h'
  rw [eqToHom_refl, Category.id_comp] at hv hv'
  subst hv hv'
  have hs' : s'.hom ▷ simpleObj T a ≫ adjointHom (s'.hom ▷ simpleObj T a) = 𝟙 _ := by
    rw [adjointHom_whiskerRight, hs, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
  rw [adjointHom_comp, Category.assoc, comp_whiskerRight, comp_whiskerRight, Category.assoc,
    Category.assoc, reassoc_of% hs', ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
    Category.id_comp]

namespace Modular

/-- Two empty words of points as a vector. -/
theorem exists_pairVec_eq_of_nil {α : Type w} {pt : α → M × Bool} {v w : List α}
    (hv : v = []) (hw : w = []) (js ks : List (Σ a b c, T.V a b c))
    (q : 𝟙_ T.Obj ⊗ 𝟙_ T.Obj = pointsObj T pt v ⊗ pointsObj T pt w) (a : M) :
    ∃ h : rawTop pt v js (rawTop pt w ks a) = a,
      pairVec v w js ks a = eqToHom (congrArg (simpleObj T) h) ≫ (λ_ (simpleObj T a)).inv ≫
        ((λ_ (𝟙_ T.Obj)).inv ≫ eqToHom q) ▷ simpleObj T a := by
  subst hv hw
  refine ⟨rfl, ?_⟩
  change (λ_ (simpleObj T a)).inv ≫ 𝟙_ T.Obj ◁ (λ_ (simpleObj T a)).inv ≫
      (α_ (𝟙_ T.Obj) (𝟙_ T.Obj) (simpleObj T a)).inv =
    𝟙 (simpleObj T a) ≫ (λ_ (simpleObj T a)).inv ≫
      ((λ_ (𝟙_ T.Obj)).inv ≫ 𝟙 (𝟙_ T.Obj ⊗ 𝟙_ T.Obj)) ▷ simpleObj T a
  monoidal

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Γ : CombinatorialMapB D V E F} {P : Type*} {L : PlaquetteCurves Γ P}
  {b : {dir : E → D // Γ.IsBranching dir}} {lab : P → M} {B : T.Braiding} {p : P}

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- An idle visit has the identity as amplitude. -/
theorem frameMatrix_visitVec_of_vert_ne (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c)
    {r : D} {out : Bool} {i : Fin (L.visitCount p)}
    (h : Γ.vert r ≠ Γ.vert (L.entryPoint p i).1) :
    (combedLayer T L b lab B p r out i).frameMatrix out (visitVec L b.1 p lab dep arr r i)
      (visitVec L b.1 p lab dep arr (Γ.firstLeg b.1 r) i)
      (visitVec L b.1 p lab dep arr (Γ.secondLeg b.1 r) i) = 1 := by
  have h₁ : Γ.vert (Γ.firstLeg b.1 r) ≠ Γ.vert (L.entryPoint p i).1 :=
    fun e => h ((vert_legs (dir := b.1) r).1.symm.trans e)
  have h₂ : Γ.vert (Γ.secondLeg b.1 r) ≠ Γ.vert (L.entryPoint p i).1 :=
    fun e => h ((vert_legs (dir := b.1) r).2.symm.trans e)
  refine Eq.trans (SplitFamily.frameMatrix_congr _ out (fun a => ?_) (fun a => ?_) fun a => ?_)
    (frameMatrix_combedLayer_of_vert_ne (T := T) (lab := lab) (B := B) b h)
  · exact exists_pairVec_eq_of_nil (exitWord_eq_nil h).1 (exitWord_eq_nil h).2 _ _ _ a
  · exact exists_pairVec_eq_of_nil (exitWord_eq_nil h₁).1 (exitWord_eq_nil h₁).2 _ _ _ a
  · exact exists_pairVec_eq_of_nil (exitWord_eq_nil h₂).1 (exitWord_eq_nil h₂).2 _ _ _ a

variable [Fintype V] (hΓ : Γ.IsTrivalent)
include hΓ

omit [Fintype E] [Fintype V] in
open Classical in
/-- The sum over the states of a vertex of a product of matrices of visits is their site tensor
where the configuration is admissible, and it vanishes elsewhere. -/
theorem sum_siteProduct_eq_siteTensor
    (A : Fin (L.visitCount p) → Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ) (v : V)
    (c' c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (∑ y' : Σ a b c, T.V a b c, ∑ y : Σ a b c, T.V a b c,
      if stateConfig Γ b.1 v y' = localConfig Γ b.1 c' v ∧
          stateConfig Γ b.1 v y = localConfig Γ b.1 c v then
        siteProduct (fun i : Fin (L.visitCount p) => Γ.vert (L.entryPoint p i).1) A v y' y
      else 0) =
      if T.IsAdmissibleAt Γ b.1 c v then
        L.siteTensor T b p A v (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v)
      else 0 := by
  have hidle : v ∉ L.plaquetteVertices p →
      siteProduct (fun i : Fin (L.visitCount p) => Γ.vert (L.entryPoint p i).1) A v = 1 :=
    fun hv => List.prod_eq_one fun A hA => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hA)
      exact if_neg fun h => hv (L.mem_plaquetteVertices_iff_exists_entryPoint.2 ⟨i, i.isLt, h⟩)
  by_cases hadm : T.IsAdmissibleAt Γ b.1 c v
  · rw [if_pos hadm, PlaquetteCurves.siteTensor]
    split_ifs with hv he
    · rfl
    · obtain ⟨y₀, hy₀⟩ := (isAdmissibleAt_iff_exists_stateConfig b.2 hΓ c v).1 hadm
      have hone := hidle hv
      simp only [hone]
      rw [Fintype.sum_eq_single y₀, Fintype.sum_eq_single y₀]
      · rw [if_pos ⟨hy₀.symm.trans he.symm, hy₀.symm⟩, Matrix.one_apply_eq]
      · exact fun y hy => if_neg fun h => hy (stateConfig_injective b.2 hΓ v
          (h.2.trans hy₀))
      · exact fun y' hy' => Finset.sum_eq_zero fun y _ => ite_eq_right_iff.2 fun h => by
          rw [Matrix.one_apply_ne fun e => hy' (stateConfig_injective b.2 hΓ v
            ((h.1.trans (he.trans hy₀))))]
    · refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun y _ =>
        ite_eq_right_iff.2 fun h => ?_
      have hone := hidle hv
      rw [hone, Matrix.one_apply_ne fun e : y' = y => he (h.1.symm.trans (e ▸ h.2))]
  · rw [if_neg hadm]
    exact Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun y _ => if_neg fun h =>
      hadm ((isAdmissibleAt_iff_exists_stateConfig b.2 hΓ c v).2 ⟨y, h.2.symm⟩)

open Classical in
/-- **The net of a curve in the junctions of its visits**: entrywise a sum over a junction for
the entry and one for the exit of every visit, where the old configuration is admissible. -/
theorem netOperator_eq_sum_timeVec :
    netOperator (T := T) L (fun q => decide (q = p)) lab B b =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun c' c =>
        if ∀ v, T.IsAdmissibleAt Γ b.1 c v then
          ∑ dep : Fin (L.visitCount p) → Σ a b c, T.V a b c, ∑ arr,
            (∏ e, scalarOf
                (rawVec (pointLabel L lab) (timeWord L b.1 p (b.1 e))
                    (timeJunctions L dep arr (b.1 e)) (T.dartLabel Γ c (b.1 e)) ≫
                  timeLink T L b lab B p e ▷ simpleObj T (T.dartLabel Γ c (b.1 e)) ≫
                  adjointHom (rawVec (pointLabel L lab) (timeWord L b.1 p (Γ.flip (b.1 e)))
                    (timeJunctions L dep arr (Γ.flip (b.1 e))) (T.dartLabel Γ c (b.1 e))))) *
              ∏ v, L.siteTensor T b p (visitAmplitude L b.1 p lab
                  (fun r i => combedLayer T L b lab B p r (decide (b.1 (Γ.edge r) = r)) i) dep arr)
                v (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v)
        else 0) := by
  let κ : D → Fin (L.visitCount p) → Type u := fun d i =>
    ({_u : Unit // (L.exitPoint (L.entryPoint p i)).1 = d} → Σ a b c, T.V a b c) ×
      ({_u : Unit // (L.entryPoint p i).1 = d} → Σ a b c, T.V a b c)
  let js : ∀ d i, κ d i → List (Σ a b c, T.V a b c) := fun d i q =>
    if h : (L.exitPoint (L.entryPoint p i)).1 = d then [q.1 ⟨(), h⟩] else []
  let ks : ∀ d i, κ d i → List (Σ a b c, T.V a b c) := fun d i q =>
    if h : (L.entryPoint p i).1 = d then [q.2 ⟨(), h⟩] else []
  let top : ∀ d i, κ d i → M → M := fun d i q a =>
    rawTop (pointLabel L lab) (exitWord L b.1 p d i) (js d i q)
      (rawTop (pointLabel L lab) (entryWord L b.1 p d i) (ks d i q) a)
  let vec : ∀ d i (q : κ d i) a, simpleObj T (top d i q a) ⟶
      curveObj T L b lab p d i ⊗ simpleObj T a :=
    fun d i q a => pairVec (exitWord L b.1 p d i) (entryWord L b.1 p d i) (js d i q) (ks d i q) a
  rw [netOperator_eq_linkedOperator hΓ, linkedOperator_eq_sum_frames hΓ
    (κ := fun d => ∀ i, κ d i) (fun d x a => stackVec (vec d) x a)
    (fun d a => sum_adjointHom_stackVec_comp (vec d)
      (fun i a => sum_adjointHom_visitVec_comp L d i a) a)
    (fun r => towerFamily (combedLayer T L b lab B p r (decide (b.1 (Γ.edge r) = r))))
    _ (fun r _ => by by_cases h : b.1 (Γ.edge r) = r <;> simp [h])]
  refine congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) (Matrix.ext fun c' c => ?_)
  simp only [Matrix.of_apply]
  -- a junction for each exit and each entry
  let φ : (Fin (L.visitCount p) → Σ a b c, T.V a b c) ×
      (Fin (L.visitCount p) → Σ a b c, T.V a b c) ≃ ∀ d i, κ d i :=
    { toFun := fun q _ i => (fun _ => q.2 i, fun _ => q.1 i)
      invFun := fun x => (fun i => (x _ i).2 ⟨(), rfl⟩, fun i => (x _ i).1 ⟨(), rfl⟩)
      left_inv := fun _ => rfl
      right_inv := fun x => by
        funext d i
        refine Prod.ext (funext ?_) (funext ?_) <;> rintro ⟨⟨⟩, h⟩ <;> subst h <;> rfl }
  -- at an edge
  have hedge : ∀ (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) (e : E),
      scalarOf (stackVec (vec (b.1 e)) (φ (dep, arr) _) (T.dartLabel Γ c (b.1 e)) ≫
        (curveGauge T L b lab B p (b.1 e) ≫
          eqToHom (congrArg (netBundle L (fun q => decide (q = p)) b.1 T lab)
            (Γ.edge_flip_apply (b.1 e)).symm) ≫
          adjointHom (curveGauge T L b lab B p (Γ.flip (b.1 e)))) ▷
            simpleObj T (T.dartLabel Γ c (b.1 e)) ≫
        adjointHom (stackVec (vec (Γ.flip (b.1 e))) (φ (dep, arr) _)
          (T.dartLabel Γ c (b.1 e)))) =
      scalarOf (rawVec (pointLabel L lab) (timeWord L b.1 p (b.1 e))
          (timeJunctions L dep arr (b.1 e)) (T.dartLabel Γ c (b.1 e)) ≫
        timeLink T L b lab B p e ▷ simpleObj T (T.dartLabel Γ c (b.1 e)) ≫
        adjointHom (rawVec (pointLabel L lab) (timeWord L b.1 p (Γ.flip (b.1 e)))
          (timeJunctions L dep arr (Γ.flip (b.1 e))) (T.dartLabel Γ c (b.1 e)))) := by
    intro dep arr e
    have hstack : ∀ d (a : M), ∃ h : stackTop (top d) (φ (dep, arr) d) a =
          rawTop (pointLabel L lab) (timeWord L b.1 p d) (timeJunctions L dep arr d) a,
        stackVec (vec d) (φ (dep, arr) d) a ≫
            (stackIso (fun y => pointObj T (pointLabel L lab y))
              (fun i : Fin (L.visitCount p) => exitWord L b.1 p d i)
              fun i => entryWord L b.1 p d i).hom ▷ simpleObj T a =
          eqToHom (congrArg (simpleObj T) h) ≫
            rawVec (pointLabel L lab) (timeWord L b.1 p d) (timeJunctions L dep arr d) a :=
      fun d a => exists_stackVec_pairVec_eq (fun i : Fin (L.visitCount p) => exitWord L b.1 p d i)
        (fun i => entryWord L b.1 p d i) (js d) (ks d) (fun i q => by
          simp only [js, ks, exitWord, entryWord]
          constructor <;> split_ifs <;> rfl) (φ (dep, arr) d) a
    obtain ⟨h, hv⟩ := hstack (b.1 e) (T.dartLabel Γ c (b.1 e))
    obtain ⟨h', hv'⟩ := hstack (Γ.flip (b.1 e)) (T.dartLabel Γ c (b.1 e))
    refine (scalarOf_conj _ _ _ _ _ _ (adjointHom_stackIso_hom _ _ _) _ h h' hv hv').trans ?_
    rw [stackIso_inv_comp_curveLink]
    rfl
  -- at a vertex
  have hvert : ∀ (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) (v : V),
      frameTensor (fun d (x : ∀ i, κ d i) a => stackVec (vec d) x a) v
          (fun r => towerFamily (combedLayer T L b lab B p r (decide (b.1 (Γ.edge r) = r))))
          (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v) (fun d => φ (dep, arr) d.1) =
        if T.IsAdmissibleAt Γ b.1 c v then
          L.siteTensor T b p (visitAmplitude L b.1 p lab
              (fun r i => combedLayer T L b lab B p r (decide (b.1 (Γ.edge r) = r)) i) dep arr)
            v (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v)
        else 0 := by
    intro dep arr v
    obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ v
    have hprod : ∀ y' y : Σ a b c, T.V a b c,
        (towerFamily (combedLayer T L b lab B p r (decide (b.1 (Γ.edge r) = r)))).frameMatrix
            (decide (b.1 (Γ.edge r) = r)) (fun a => stackVec (vec r) (φ (dep, arr) r) a)
            (fun a => stackVec (vec (Γ.firstLeg b.1 r)) (φ (dep, arr) _) a)
            (fun a => stackVec (vec (Γ.secondLeg b.1 r)) (φ (dep, arr) _) a) y' y =
          siteProduct (fun i : Fin (L.visitCount p) => Γ.vert (L.entryPoint p i).1)
            (visitAmplitude L b.1 p lab
              (fun r i => combedLayer T L b lab B p r (decide (b.1 (Γ.edge r) = r)) i) dep arr)
            v y' y := by
      intro y' y
      refine (congrFun (congrFun (frameMatrix_towerFamily _ _ (vec r)
        (vec (Γ.firstLeg b.1 r)) (vec (Γ.secondLeg b.1 r)) (φ (dep, arr) r) (φ (dep, arr) _)
        (φ (dep, arr) _)) y') y).trans ?_
      refine congrFun (congrFun ?_ y') y
      unfold towerProduct siteProduct
      refine congrArg (fun A : Fin (L.visitCount p) →
        Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ => (List.ofFn A).reverse.prod)
        (funext fun i => ?_)
      split_ifs with hi
      · rw [visitAmplitude, Finset.sum_eq_single r]
        · rw [if_pos ⟨hrv.trans hi.symm, hr⟩]
          rfl
        · exact fun d _ hd => if_neg fun h =>
            hd (b.2.isRoot_unique hΓ (h.1.trans (hi.trans hrv.symm)) h.2 hr)
        · simp
      · exact frameMatrix_visitVec_of_vert_ne dep arr fun e => hi (e.symm.trans hrv)
    rw [frameTensor_eq hΓ _ hrv hr]
    simp only [hprod]
    exact sum_siteProduct_eq_siteTensor hΓ _ v c' c
  rw [← φ.sum_comp, Fintype.sum_prod_type]
  simp only [hedge, hvert, Finset.prod_ite_zero, Finset.mem_univ, forall_const, mul_ite, mul_zero]
  split_ifs
  · rfl
  · simp

end Modular

end LatticeConjectures
