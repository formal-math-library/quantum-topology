import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianClasses
import Canon.Lemmas.InfinityCat.CylinderNerve

/-!
# Composites in a fibre from triangles over a strict Segal simplicial set

Let `q : E ⟶ S` be an inner fibration and `β : K ⟶ S` a map out of a strict Segal simplicial set,
for example a nerve.  A chain of triangles of `E` over triangles of `K` joining three edges of the
fibre at `β a`, in which all the edges of `K` cancel, shows that one is the composite of the other
two.  The last link of the chain is a square of a family parametrised by an edge of the base.

## Main results

* `InfinityCat.homMk_comp_eq_of_family`: the composite.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory mapHomotopyCategory_homMk)

noncomputable section

namespace InfinityCat

/-- The composite of `m` and `k` is `r` when a chain of triangles joins them. -/
theorem homMk_comp_eq_of_triangles {P : SSet.{u}} [Quasicategory P] {x y z : P _⦋0⦌}
    (m : Edge x y) (k : Edge y z) (r : Edge x z) (v w s t l l' : P _⦋2⦌)
    (hv : P.δ 2 v = m.edge) (hvw : P.δ 1 v = P.δ 1 w) (hsv : P.δ 2 s = P.δ 0 v)
    (hs : P.δ 1 s = k.edge) (htw : P.δ 2 t = P.δ 2 w) (ht : P.δ 1 t = P.σ 0 x)
    (hlw : P.δ 2 l' = P.δ 0 w) (hls : P.δ 0 l' = P.δ 0 s) (hlt : P.δ 2 l = P.δ 0 t)
    (hl : P.δ 0 l = r.edge) (hll : P.δ 1 l = P.δ 1 l') :
    HomotopyCategory.homMk m.toTruncated ≫ HomotopyCategory.homMk k.toTruncated =
      HomotopyCategory.homMk r.toTruncated := by
  have h₀₂ : ∀ τ : P _⦋2⦌, P.δ 0 (P.δ 2 τ) = P.δ 1 (P.δ 0 τ) := fun τ =>
    δ_comp_δ_apply (S := P) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) τ
  have h₀₁ : ∀ τ : P _⦋2⦌, P.δ 0 (P.δ 1 τ) = P.δ 0 (P.δ 0 τ) := fun τ =>
    δ_comp_δ_apply (S := P) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl τ
  have h₁₂ : ∀ τ : P _⦋2⦌, P.δ 1 (P.δ 2 τ) = P.δ 1 (P.δ 1 τ) := fun τ =>
    δ_comp_δ_apply (S := P) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl τ
  let x' := P.δ 0 (P.δ 2 w)
  let y' := P.δ 0 (P.δ 0 v)
  let B : Edge y y' := Edge.mk (P.δ 0 v) (by rw [← h₀₂, hv]; exact m.tgt_eq) rfl
  let C : Edge x x' := Edge.mk (P.δ 2 w) (by rw [h₁₂, ← hvw, ← h₁₂, hv]; exact m.src_eq) rfl
  let R : Edge x' y' := Edge.mk (P.δ 0 w) (h₀₂ w).symm (by rw [← h₀₁, ← hvw, h₀₁])
  let N : Edge x y' := Edge.mk (P.δ 1 v) (by rw [← h₁₂, hv]; exact m.src_eq) (h₀₁ v)
  let A : Edge x' x := Edge.mk (P.δ 0 t) (by rw [← h₀₂, htw])
    (by rw [← h₀₁, ht]; exact δ_comp_σ_self_apply 0 x)
  let G : Edge y' z := Edge.mk (P.δ 0 s) (by rw [← h₀₂, hsv])
    (by rw [← h₀₁, hs]; exact k.tgt_eq)
  let D : Edge x' z := Edge.mk (P.δ 1 l) (by rw [← h₁₂, hlt]; exact A.src_eq)
    (by rw [h₀₁, hl]; exact r.tgt_eq)
  have e₁ := (TwoCells.nonempty_compStruct_iff m B N).1 ⟨Edge.CompStruct.mk v hv rfl rfl⟩
  have e₂ := (TwoCells.nonempty_compStruct_iff C R N).1 ⟨Edge.CompStruct.mk w rfl rfl hvw.symm⟩
  have e₃ := (TwoCells.nonempty_compStruct_iff B G k).1 ⟨Edge.CompStruct.mk s hsv rfl hs⟩
  have e₄ := (TwoCells.nonempty_compStruct_iff C A (Edge.id x)).1
    ⟨Edge.CompStruct.mk t htw rfl ht⟩
  have e₅ := (TwoCells.nonempty_compStruct_iff A r D).1 ⟨Edge.CompStruct.mk l hlt hl rfl⟩
  have e₆ := (TwoCells.nonempty_compStruct_iff R G D).1
    ⟨Edge.CompStruct.mk l' hlw hls hll.symm⟩
  rw [← e₃, ← Category.assoc, e₁, ← e₂, Category.assoc, e₆, ← e₅, ← Category.assoc, e₄]
  erw [HomotopyCategory.homMk_id, Category.id_comp]

/-- In a base change along a map out of a strict Segal simplicial set the morphisms of a fibre
inject into those of the homotopy category of the total simplicial set. -/
theorem injective_map_of_isPullback {P B E S : SSet.{u}} [B.IsStrictSegal] [Quasicategory P]
    {j : P ⟶ E} {π : P ⟶ B} {q : E ⟶ S} [InnerFibration q] {β : B ⟶ S}
    (hP : IsPullback j π q β) {a : B _⦋0⦌}
    (J : (fibre q (β.app _ a) : SSet.{u}) ⟶ P) (hJj : J ≫ j = (fibre q (β.app _ a)).ι)
    (hJπ : J ≫ π = SSet.const a) (x y : (fibre q (β.app _ a) : SSet.{u}) _⦋0⦌) :
    Function.Injective fun m : HomotopyCategory.mk (V := (truncation 2).obj
        (fibre q (β.app _ a) : SSet.{u})) x ⟶ HomotopyCategory.mk y =>
      (mapHomotopyCategory ((truncation 2).map J)).map m := fun m m' h => by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq m'
  replace h := (mapHomotopyCategory_homMk _ e.toTruncated).symm.trans
    (h.trans (mapHomotopyCategory_homMk _ e'.toTruncated))
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (e.map J) (Edge.id _) (e'.map J)).2 (by
    erw [HomotopyCategory.homMk_id, Category.comp_id]
    exact h)
  have hj : ∀ {d} z, j.app d (J.app d z) = (fibre q (β.app _ a)).ι.app d z := fun z =>
    congrArg (fun φ => φ.app _ z) hJj
  have hπ : ∀ z : (fibre q (β.app _ a) : SSet.{u}) _⦋1⦌, π.app _ (J.app _ z) = B.σ 0 a := fun z =>
    (congrArg (fun φ => φ.app _ z) hJπ).trans
      (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => B.map φ.op a) (Subsingleton.elim _ _))
  have hs : π.app _ s.simplex = B.σ 1 (B.σ 0 a) := by
    refine eq_of_δ_two_of_δ_zero ?_ ?_
    · rw [← δ_naturality_apply, s.d₂]
      exact (hπ e.edge).trans (δ_comp_σ_succ_apply 1 (B.σ 0 a)).symm
    · rw [← δ_naturality_apply, s.d₀]
      exact (congrArg (π.app _) ((σ_naturality_apply J 0 y).symm.trans rfl)).trans
        ((hπ _).trans (((δ_comp_σ_of_le_apply (i := 0) (j := 0) (Fin.zero_le _) (B.σ 0 a))).trans
          (congrArg (B.σ 0) (δ_comp_σ_self_apply 0 a))).symm)
  refine homMk_eq_of_homotopy (j.app _ s.simplex) (Or.inl ?_) (Or.inl ⟨?_, ?_, ?_⟩)
  · rw [← σ_naturality_apply, ← σ_naturality_apply, ← hs]
    exact congrArg (fun φ => φ.app _ s.simplex) hP.w
  · rw [← δ_naturality_apply, s.d₂]
    exact hj e.edge
  · rw [← δ_naturality_apply, s.d₁]
    exact hj e'.edge
  · rw [← δ_naturality_apply, s.d₀]
    exact (σ_naturality_apply j 0 _).trans (congrArg (E.σ 0) (hj y))

/-- **A composite in a fibre.**  Let `m`, `k`, `r` be edges of the fibre at `β a`.  Triangles
`v = (m, b, n)` and `w = (c, ρ', n)` over the degenerate triangles of an edge `η` of the base,
triangles `s = (b, G, k)` and `t = (c, X, id)` over a triangle `T` from `η` and `U ε` to the
degenerate edge at `a`, and a family over `U` whose square on `ε` and `ρ` has the sides `X`, `r`,
`ρ'`, `G` show that `r` is the composite of `m` and `k`. -/
theorem homMk_comp_eq_of_family {K L M E S : SSet.{u}} [Quasicategory S] [Quasicategory K]
    [K.IsStrictSegal] {q : E ⟶ S} [InnerFibration q] (β : K ⟶ S) (U : L ⟶ K) (Λ : L ⊗ M ⟶ E)
    (hΛ : Λ ≫ q = fst L M ≫ U ≫ β) {a : K _⦋0⦌}
    {x y z : (fibre q (β.app _ a) : SSet.{u}) _⦋0⦌} (m : Edge x y) (k : Edge y z) (r : Edge x z)
    (v w s t : E _⦋2⦌) (η : K _⦋1⦌) (T : K _⦋2⦌) (ε : L _⦋1⦌) (ρ : M _⦋1⦌)
    (hv : q.app _ v = β.app _ (K.σ 0 η)) (hw : q.app _ w = β.app _ (K.σ 1 η))
    (hs : q.app _ s = β.app _ T) (ht : q.app _ t = β.app _ T)
    (hT₂ : K.δ 2 T = η) (hT₁ : K.δ 1 T = K.σ 0 a) (hT₀ : K.δ 0 T = U.app _ ε)
    (hv₂ : E.δ 2 v = m.edge.1) (hvw : E.δ 1 v = E.δ 1 w) (hsv : E.δ 2 s = E.δ 0 v)
    (hs₁ : E.δ 1 s = k.edge.1) (htw : E.δ 2 t = E.δ 2 w) (ht₁ : E.δ 1 t = E.σ 0 x.1)
    (hw₀ : E.δ 0 w = Λ.app _ (L.σ 0 (L.δ 1 ε), ρ))
    (hs₀ : E.δ 0 s = Λ.app _ (ε, M.σ 0 (M.δ 0 ρ)))
    (ht₀ : E.δ 0 t = Λ.app _ (ε, M.σ 0 (M.δ 1 ρ)))
    (hr : r.edge.1 = Λ.app _ (L.σ 0 (L.δ 0 ε), ρ)) :
    HomotopyCategory.homMk m.toTruncated ≫ HomotopyCategory.homMk k.toTruncated =
      HomotopyCategory.homMk r.toTruncated := by
  let P := Limits.pullback q β
  let j : P ⟶ E := Limits.pullback.fst q β
  let π : P ⟶ K := Limits.pullback.snd q β
  have hP : IsPullback j π q β := IsPullback.of_hasPullback q β
  have : InnerFibration π := ⟨MorphismProperty.of_isPullback hP ‹InnerFibration q›.mem⟩
  have : Quasicategory P := quasicategory_of_innerFibration π
  let J : (fibre q (β.app _ a) : SSet.{u}) ⟶ P :=
    hP.lift (fibre q (β.app _ a)).ι (SSet.const a) (by rw [fibre_ι_comp, const_comp])
  have hJj : J ≫ j = (fibre q (β.app _ a)).ι := hP.lift_fst _ _ _
  have hJπ : J ≫ π = SSet.const a := hP.lift_snd _ _ _
  have face : ∀ (i i' : Fin 3) (c c' : P _⦋2⦌), E.δ i (j.app _ c) = E.δ i' (j.app _ c') →
      K.δ i (π.app _ c) = K.δ i' (π.app _ c') → P.δ i c = P.δ i' c' := fun i i' c c' h₁ h₂ =>
    app_ext_of_isPullback hP
      (by simpa only [δ_naturality_apply] using h₁) (by simpa only [δ_naturality_apply] using h₂)
  have faceJ : ∀ (i : Fin 3) (c : P _⦋2⦌) e, E.δ i (j.app _ c) = Subtype.val e →
      K.δ i (π.app _ c) = K.σ 0 a → P.δ i c = J.app _ e := fun i c e h₁ h₂ =>
    app_ext_of_isPullback hP
      ((δ_naturality_apply j i c).trans (h₁.trans (congrArg (fun φ => φ.app _ e) hJj).symm))
      ((δ_naturality_apply π i c).trans (h₂.trans ((congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ =>
        K.map φ.op a) (Subsingleton.elim _ _)).trans (congrArg (fun φ => φ.app _ e) hJπ).symm)))
  have hη₁ : K.δ 1 η = a := by
    rw [← hT₂]
    exact ((δ_comp_δ_apply (S := K) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl T).trans
      ((congrArg (K.δ 1) hT₁).trans (δ_comp_σ_succ_apply 0 a)))
  have hη₀ : K.δ 0 η = U.app _ (L.δ 1 ε) := by
    rw [← hT₂, δ_naturality_apply, ← hT₀]
    exact δ_comp_δ_apply (S := K) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) T
  have hε₀ : U.app _ (L.δ 0 ε) = a := by
    rw [δ_naturality_apply, ← hT₀]
    exact (δ_comp_δ_apply (S := K) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl T).symm.trans
      ((congrArg (K.δ 0) hT₁).trans (δ_comp_σ_self_apply 0 a))
  have hL : ∀ x' y', q.app _ (Λ.app (op ⦋2⦌) (x', y')) = β.app _ (U.app _ x') := fun x' y' =>
    congrArg (fun φ => φ.app _ ((x', y') : (L ⊗ M).obj _)) hΛ
  have hδΛ : ∀ (i : Fin 3) (x' : L _⦋2⦌) (y' : M _⦋2⦌),
      E.δ i (Λ.app _ (x', y')) = Λ.app _ (L.δ i x', M.δ i y') :=
    fun i x' y' => (δ_naturality_apply Λ i _).symm
  obtain ⟨v', hv', hv''⟩ := exists_app_of_isPullback hP v _ hv
  obtain ⟨w', hw', hw''⟩ := exists_app_of_isPullback hP w _ hw
  obtain ⟨s', hs', hs''⟩ := exists_app_of_isPullback hP s _ hs
  obtain ⟨t', ht', ht''⟩ := exists_app_of_isPullback hP t _ ht
  obtain ⟨l, hl', hl''⟩ := exists_app_of_isPullback hP
    (Λ.app _ (L.σ 1 ε, M.σ 0 ρ)) _ (hL _ _)
  obtain ⟨l', hk', hk''⟩ := exists_app_of_isPullback hP
    (Λ.app _ (L.σ 0 ε, M.σ 1 ρ)) _ (hL _ _)
  refine injective_map_of_isPullback hP J hJj hJπ x z ?_
  refine ((mapHomotopyCategory ((truncation 2).map J)).map_comp _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) (mapHomotopyCategory_homMk _ _) (mapHomotopyCategory_homMk _ _)).trans
    (Eq.trans ?_ (mapHomotopyCategory_homMk _ _).symm)
  refine homMk_comp_eq_of_triangles (m.map J) (k.map J) (r.map J) v' w' s' t' l l'
    (faceJ 2 _ _ ?_ ?_) (face 1 1 _ _ ?_ ?_) (face 2 0 _ _ ?_ ?_) (faceJ 1 _ _ ?_ ?_)
    (face 2 2 _ _ ?_ ?_) ((faceJ 1 _ _ ?_ ?_).trans (σ_naturality_apply J 0 x))
    (face 2 0 _ _ ?_ ?_) (face 0 0 _ _ ?_ ?_) (face 2 0 _ _ ?_ ?_) (faceJ 0 _ _ ?_ ?_)
    (face 1 1 _ _ ?_ ?_)
  · rw [hv', hv₂]
    rfl
  · rw [hv'']
    exact (δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) η).trans
      (congrArg (K.σ 0) hη₁)
  · rw [hv', hw', hvw]
  · rw [hv'', hw'']
    exact (δ_comp_σ_succ_apply 0 η).trans (δ_comp_σ_self_apply 1 η).symm
  · rw [hs', hsv, hv']
  · rw [hs'', hT₂, hv'']
    exact (δ_comp_σ_self_apply 0 η).symm
  · rw [hs', hs₁]
    rfl
  · rw [hs'']
    exact hT₁
  · rw [ht', htw, hw']
  · rw [ht'', hT₂, hw'']
    exact (δ_comp_σ_succ_apply 1 η).symm
  · rw [ht', ht₁]
    exact (σ_naturality_apply (fibre q (β.app _ a)).ι 0 x).symm
  · rw [ht'']
    exact hT₁
  · rw [hk', hw', hδΛ, hw₀]
    exact congrArg (Λ.app _) (Prod.ext
      (δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) ε)
      (δ_comp_σ_succ_apply 1 ρ))
  · rw [hk'', hw'', ← δ_naturality_apply]
    exact (((congrArg (U.app _)
      (δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) ε))).trans
        (σ_naturality_apply U 0 _)).trans
      ((δ_comp_σ_of_le_apply (i := 0) (j := 0) (Fin.zero_le _) η).trans
        (congrArg (K.σ 0) hη₀)).symm
  · rw [hk', hs', hs₀, hδΛ]
    exact congrArg (Λ.app _) (Prod.ext (δ_comp_σ_self_apply 0 ε)
      (δ_comp_σ_of_le_apply (i := 0) (j := 0) (Fin.zero_le _) ρ))
  · rw [hk'', hs'', hT₀, ← δ_naturality_apply]
    exact congrArg (U.app _) (δ_comp_σ_self_apply 0 ε)
  · rw [hl', ht', hδΛ, ht₀]
    exact congrArg (Λ.app _) (Prod.ext (δ_comp_σ_succ_apply 1 ε)
      (δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) ρ))
  · rw [hl'', ht'', hT₀, ← δ_naturality_apply]
    exact congrArg (U.app _) (δ_comp_σ_succ_apply 1 ε)
  · rw [hl', hδΛ]
    exact (congrArg (Λ.app _) (Prod.ext (δ_comp_σ_of_le_apply (i := 0) (j := 0) (Fin.zero_le _) ε)
      (δ_comp_σ_self_apply 0 ρ))).trans hr.symm
  · rw [hl'', ← δ_naturality_apply]
    exact (congrArg (U.app _)
      (δ_comp_σ_of_le_apply (i := 0) (j := 0) (Fin.zero_le _) ε)).trans
        ((σ_naturality_apply U 0 _).trans (congrArg (K.σ 0) hε₀))
  · rw [hl', hk', hδΛ, hδΛ]
    exact congrArg (Λ.app _) (Prod.ext
      ((δ_comp_σ_self_apply 1 ε).trans (δ_comp_σ_succ_apply 0 ε).symm)
      ((δ_comp_σ_succ_apply 0 ρ).trans (δ_comp_σ_self_apply 1 ρ).symm))
  · rw [hl'', hk'', ← δ_naturality_apply, ← δ_naturality_apply]
    exact congrArg (U.app _)
      ((δ_comp_σ_self_apply 1 ε).trans (δ_comp_σ_succ_apply 0 ε).symm)

end InfinityCat
