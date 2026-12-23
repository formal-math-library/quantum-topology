/-
Boundary conditions on the union of two manifolds with a cylinder between them.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.CutConditions
import Canon.Lemmas.FurtherProofs.BlobGluing.StretchedUnion

/-!
# Boundary conditions on `M ∪ Y × [0, 1] ∪ M'`

The boundary of `M ∪ Y × [0, 1] ∪ M'` consists of the rest of the boundaries of `M` and `M'` and of
the side `∂Y × [0, 1]`.  Fields on the two rests that restrict to `d` on `∂Y` have exactly one
common boundary condition with the product field of `d` on the side.

## Main definitions

* `PLBlob.GluedAlong.stretchConditions`: the boundary conditions.

## Main results

* `PLBlob.GluedAlong.subsingleton_stretchConditions`: uniqueness.
* `PLBlob.GluedAlong.nonempty_stretchConditions`: existence.
* `PLBlob.GluedAlong.bd_mem_stretchConditions`: fields on the parts below and above a height form a
  field with such a boundary value.
* `PLBlob.GluedAlong.restricts_stretch`: cutting a field at a height.
-/

open Set PLTopology

noncomputable section

namespace PLBlob.GluedAlong

open SystemOfFields

variable {n k : ℕ} {S : SystemOfFields n} {M M' W : Manifold (k + 1)} {Y : Manifold k}
  (G : GluedAlong M M' Y W)

theorem isPL_leftRest : IsPL G.leftRest :=
  isPL_cons (isPL_const (⟨0, trivial⟩ : (univ : Set ℝ)))
    (G.isPL_inl.comp (M.isPL_incl.comp G.left.isPL_restIncl)) fun _ => rfl

theorem isPL_rightRest : IsPL G.rightRest :=
  isPL_cons (isPL_const (⟨1, trivial⟩ : (univ : Set ℝ)))
    (G.isPL_inr.comp (M'.isPL_incl.comp G.right.isPL_restIncl)) fun _ => rfl

theorem leftRest_injective : Function.Injective G.leftRest := fun _ _ h =>
  G.left.restIncl_injective (M.incl_injective (G.inl_injective
    (cons_eq_cons_iff.1 (congrArg Subtype.val h)).2))

theorem rightRest_injective : Function.Injective G.rightRest := fun _ _ h =>
  G.right.restIncl_injective (M'.incl_injective (G.inr_injective
    (cons_eq_cons_iff.1 (congrArg Subtype.val h)).2))

theorem leftRest_ne_rightRest (x : G.left.rest) (y : G.right.rest) :
    G.leftRest x ≠ G.rightRest y := fun h =>
  zero_ne_one (cons_eq_cons_iff.1 (congrArg Subtype.val h)).1

section Corner

variable {G} {ι : Y.bdry → G.left.rest} {ι' : Y.bdry → G.right.rest}

theorem leftRest_eq_side_iff
    (hι : ∀ x y, G.left.restIncl x = G.left.incl y ↔ ∃ z, x = ι z ∧ y = Y.bdryIncl z)
    (x : G.left.rest) (q : Y.bdry.cylinder .unit) :
    G.leftRest x = G.side q ↔ ∃ y, x = ι y ∧ q = Y.bdry.cylinderStart .unit y := by
  constructor
  · intro h
    obtain ⟨h0, h1⟩ := cons_eq_cons_iff.1 (congrArg Subtype.val h)
    obtain ⟨z, rfl, hz⟩ := (hι _ _).1 (M.incl_injective (G.inl_injective h1))
    exact ⟨z, rfl, Manifold.cylinder_ext (Subtype.ext h0.symm) (Y.bdryIncl_injective hz)⟩
  · rintro ⟨y, rfl, rfl⟩
    exact Subtype.ext (cons_eq_cons_iff.2
      ⟨rfl, congrArg (G.inl ∘ M.incl) ((hι _ _).2 ⟨y, rfl, rfl⟩)⟩)

theorem rightRest_eq_side_iff
    (hι : ∀ x y, G.right.restIncl x = G.right.incl y ↔ ∃ z, x = ι' z ∧ y = Y.bdryIncl z)
    (x : G.right.rest) (q : Y.bdry.cylinder .unit) :
    G.rightRest x = G.side q ↔ ∃ y, x = ι' y ∧ q = Y.bdry.cylinderEnd .unit y := by
  have hs (y : Y) : G.inl (M.incl (G.left.incl y)) = G.inr (M'.incl (G.right.incl y)) :=
    G.isCover.apply_eq y
  constructor
  · intro h
    obtain ⟨h0, h1⟩ := cons_eq_cons_iff.1 (congrArg Subtype.val h)
    obtain ⟨z, rfl, hz⟩ := (hι _ _).1 (M'.incl_injective (G.inr_injective (h1.trans (hs _))))
    exact ⟨z, rfl, Manifold.cylinder_ext (Subtype.ext h0.symm) (Y.bdryIncl_injective hz)⟩
  · rintro ⟨y, rfl, rfl⟩
    exact Subtype.ext (cons_eq_cons_iff.2 ⟨rfl,
      (congrArg (G.inr ∘ M'.incl) ((hι _ _).2 ⟨y, rfl, rfl⟩)).trans (hs _).symm⟩)

end Corner

theorem mem_range_rest_or_side {β : G.left.rest → G.stretch.boundary}
    {τ : G.right.rest → G.stretch.boundary} {σ : Y.bdry.cylinder .unit → G.stretch.boundary}
    (hβ : G.stretch.incl ∘ β = G.leftRest) (hτ : G.stretch.incl ∘ τ = G.rightRest)
    (hσ : G.stretch.incl ∘ σ = G.side) (w : G.stretch.boundary) :
    w ∈ range β ∨ w ∈ range τ ∨ w ∈ range σ := by
  refine (G.mem_range_stretch_incl.1 ⟨w, rfl⟩).imp ?_ (.imp ?_ ?_) <;> rintro ⟨x, hx⟩
  exacts [⟨x, G.stretch.incl_injective ((congrFun hβ x).trans hx)⟩,
    ⟨x, G.stretch.incl_injective ((congrFun hτ x).trans hx)⟩,
    ⟨x, G.stretch.incl_injective ((congrFun hσ x).trans hx)⟩]

variable (r : S.Field G.left.rest) (r' : S.Field G.right.rest) (d : S.Field Y.bdry)

/-- The boundary conditions on `M ∪ Y × [0, 1] ∪ M'` that restrict to `r` and to `r'`, and to the
product field of `d` on the side. -/
def stretchConditions : Set (S.Field G.stretch.boundary) :=
  {c | S.RestrictsBd G.leftRest c r ∧ S.RestrictsBd G.rightRest c r' ∧
    ∃ z, S.Restricts (Y.bdry.cylinderProj .unit) d z ∧ S.RestrictsBd G.side c z}

/-- There is at most one boundary condition. -/
theorem subsingleton_stretchConditions : (G.stretchConditions r r' d).Subsingleton := by
  rintro c ⟨hl, hr, z, hz, hs⟩ c' ⟨hl', hr', z', hz', hs'⟩
  obtain rfl := S.restricts_unique hz hz'
  obtain ⟨β, hβ, hcβ, hcβ'⟩ := hl.exists_common hl'
  obtain ⟨τ, hτ, hcτ, hcτ'⟩ := hr.exists_common hr'
  obtain ⟨σ, hσ, hcσ, hcσ'⟩ := hs.exists_common hs'
  have hcover := G.mem_range_rest_or_side hβ hτ hσ
  cases k with
  | zero =>
    exact eq_of_restricts₂ (fun w => (hcover w).imp id (Or.resolve_right · fun ⟨q, _⟩ =>
      q.2.2.elim fun _ h => h.1)) hcβ hcτ hcβ' hcτ'
  | succ k => exact eq_of_restricts₃ hcover hcβ hcτ hcσ hcβ' hcτ' hcσ'

theorem isPL_side : IsPL G.side :=
  (G.isPL_cylinderIncl subset_rfl).comp (Y.isPL_cylinderSide .unit)

theorem side_injective : Function.Injective G.side :=
  (G.cylinderIncl_injective subset_rfl).comp (Y.cylinderSide_injective .unit)

variable {G r r' d}

/-- Boundary conditions on `M ∪ Y × [0, 1] ∪ M'` exist. -/
theorem nonempty_stretchConditions
    (hr : ∀ ι, G.left.restIncl ∘ ι = G.left.incl ∘ Y.bdryIncl → S.Restricts ι r d)
    (hr' : ∀ ι, G.right.restIncl ∘ ι = G.right.incl ∘ Y.bdryIncl → S.Restricts ι r' d)
    (hk : k - 1 < n) : (G.stretchConditions r r' d).Nonempty := by
  obtain ⟨ι, hι, hιr, hιl⟩ := G.left.exists_corner
  obtain ⟨ι', hι', hιr', hιl'⟩ := G.right.exists_corner
  replace hr := hr ι (funext fun y => (hιl _ _).2 ⟨y, rfl, rfl⟩)
  replace hr' := hr' ι' (funext fun y => (hιl' _ _).2 ⟨y, rfl, rfl⟩)
  obtain ⟨β, hβ, hβl⟩ := exists_incl_comp_eq G.isPL_leftRest fun x =>
    G.mem_range_stretch_incl.2 (.inl ⟨x, rfl⟩)
  obtain ⟨τ, hτ, hτr⟩ := exists_incl_comp_eq G.isPL_rightRest fun x =>
    G.mem_range_stretch_incl.2 (.inr (.inl ⟨x, rfl⟩))
  obtain ⟨σ, hσ, hσs⟩ := exists_incl_comp_eq G.isPL_side fun x =>
    G.mem_range_stretch_incl.2 (.inr (.inr ⟨x, rfl⟩))
  obtain ⟨z, hz⟩ := S.exists_restricts_product hk (.inl (Y.bdry.isProduct_cylinderProj .unit)) d
  suffices ∃ c, S.Restricts β c r ∧ S.Restricts τ c r' ∧ S.Restricts σ c z by
    obtain ⟨c, hcr, hcr', hcz⟩ := this
    exact ⟨c, ⟨β, hβl, hcr⟩, ⟨τ, hτr, hcr'⟩, z, hz, σ, hσs, hcz⟩
  have hcover := G.mem_range_rest_or_side hβl hτr hσs
  have hne (x y) : β x ≠ τ y := fun h => G.leftRest_ne_rightRest x y <|
    (congrFun hβl x).symm.trans ((congrArg G.stretch.incl h).trans (congrFun hτr y))
  have hβi : Function.Injective β := (hβl ▸ G.leftRest_injective).of_comp
  have hτi : Function.Injective τ := (hτr ▸ G.rightRest_injective).of_comp
  cases k with
  | zero =>
    have hE : IsEmpty Y.bdry := ⟨fun y => y.2.elim fun _ h => h.1⟩
    have hE' : IsEmpty (Y.bdry.cylinder .unit) := ⟨fun q => hE.false (Y.bdry.cylinderProj .unit q)⟩
    have hsum : Manifold.IsSum β τ := ⟨hβ, hτ, hβi, hτi, disjoint_left.2 (by
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact hne x y hy.symm), codisjoint_iff.2 (eq_univ_of_forall fun w =>
        (hcover w).imp id (Or.resolve_right · fun ⟨q, _⟩ => hE'.false q))⟩
    obtain ⟨c, hcr, hcr'⟩ := S.exists_sum hsum r r'
    have := S.restricts_comp (restricts_of_isEmpty (isEmptyElim : Y.bdry → _) c d) hz
    exact ⟨c, hcr, hcr', (funext isEmptyElim : _ = σ) ▸ this⟩
  | succ k =>
    have hσi : Function.Injective σ := (hσs ▸ G.side_injective).of_comp
    have hs : IsEnd (Y.bdry.cylinderStart .unit) := .inl rfl
    have he : IsEnd (Y.bdry.cylinderEnd .unit) := .inr rfl
    have hzd {s : Y.bdry → Y.bdry.cylinder .unit} (hs : IsEnd s) : S.Restricts s z d :=
      S.restricts_of_comp hs.isPL hz ((funext hs.proj : Y.bdry.cylinderProj .unit ∘ s = id) ▸
        S.restricts_id d)
    refine exists_restricts_of_seams hβ hτ hσ hβi hτi hσi hι hι' hs.isPL he.isPL
      (Y.bdry.cylinderStart_injective .unit) (Y.bdry.cylinderEnd_injective .unit) hιr hιr' hs.mem
      he.mem hcover hne (fun x q => ?_) (fun x q => ?_) hr hr' (hzd hs) (hzd he)
    · rw [← leftRest_eq_side_iff hιl, ← hβl, ← hσs]
      exact G.stretch.incl_injective.eq_iff.symm
    · rw [← rightRest_eq_side_iff hιl', ← hτr, ← hσs]
      exact G.stretch.incl_injective.eq_iff.symm

theorem bd_mem_stretch_iff {w : S.Field G.stretch} : S.bd w ∈ G.stretchConditions r r' d ↔
    S.Restricts G.leftRest w r ∧ S.Restricts G.rightRest w r' ∧
      ∃ z, S.Restricts (Y.bdry.cylinderProj .unit) d z ∧ S.Restricts G.side w z := by
  simp only [stretchConditions, mem_ofPred_eq, restrictsBd_bd_iff G.isPL_leftRest,
    restrictsBd_bd_iff G.isPL_rightRest, restrictsBd_bd_iff G.isPL_side,
    fun q => G.mem_range_stretch_incl.2 (.inl ⟨q, rfl⟩),
    fun q => G.mem_range_stretch_incl.2 (.inr (.inl ⟨q, rfl⟩)),
    fun q => G.mem_range_stretch_incl.2 (.inr (.inr ⟨q, rfl⟩)), implies_true, true_and]

/-- Fields on the two parts below and above a height form a field with such a boundary value. -/
theorem bd_mem_stretchConditions {t : ℝ} (h : 0 < t) (h' : t < 1) (hk : k - 1 < n)
    {x x' : S.Field Y} {w : S.Field G.stretch}
    {u : S.Field (G.left.collar (.mk h) _ (.inl rfl))}
    {v : S.Field (G.right.collar (.mk h') _ (.inr rfl))}
    (hu : S.Restricts (G.leftIncl rfl h'.le) w u) (hv : S.Restricts (G.rightIncl h.le rfl) w v)
    (hu' : S.bd u ∈ S.boundaryConditions (.mk h) (G.left.collarRest _ _)
      (G.left.collarCylinder _ _ ∘ Y.cylinderEnd _) (G.left.collarCylinder _ _ ∘ Y.cylinderSide _)
      r x d)
    (hv' : S.bd v ∈ S.boundaryConditions (.mk h') (G.right.collarRest _ _)
      (G.right.collarCylinder _ _ ∘ Y.cylinderStart _)
      (G.right.collarCylinder _ _ ∘ Y.cylinderSide _) r' x' d) :
    S.bd w ∈ G.stretchConditions r r' d := by
  obtain ⟨hr, -, z₁, hz₁, hu₁⟩ := (bd_mem_collar_right_iff _).1 hu'
  obtain ⟨hr', -, z₂, hz₂, hv₂⟩ := (bd_mem_collar_left_iff _).1 hv'
  obtain ⟨z, hz⟩ := S.exists_restricts_product hk (.inl (Y.bdry.isProduct_cylinderProj .unit)) d
  obtain ⟨_, _, -, -, hd⟩ := Y.bdry.exists_isCover_cylinder h h'
  have e : G.side ∘ Y.bdry.cylinderIncl (OneBall.subset_right h h') =
      G.rightIncl h.le rfl ∘ G.right.collarCylinder _ _ ∘ Y.cylinderSide _ :=
    congrArg (· ∘ Y.cylinderSide _) (G.rightIncl_comp_collarCylinder h.le rfl).symm
  exact bd_mem_stretch_iff.2 ⟨S.restricts_comp hu hr, S.restricts_comp hv hr', z, hz,
    restricts_of_isCover hd (S.restricts_of_comp (Y.bdry.isPL_cylinderIncl _) hz hz₁)
      (S.restricts_of_comp (Y.bdry.isPL_cylinderIncl _) hz hz₂) (S.restricts_comp hu hu₁ :)
      (e ▸ S.restricts_comp hv hv₂)⟩

/-- Cutting a field on `M ∪ Y × [0, 1] ∪ M'`. -/
theorem restricts_stretch {t : ℝ} (h : 0 < t) (h' : t < 1) (hk : k - 1 < n) {w : S.Field G.stretch}
    {w₁ : S.Field (G.left.collar (.mk h) _ (.inl rfl))}
    {w₂ : S.Field (G.right.collar (.mk h') _ (.inr rfl))}
    (h₁ : S.Restricts (G.leftIncl rfl h'.le) w w₁) (h₂ : S.Restricts (G.rightIncl h.le rfl) w w₂)
    (hw : S.bd w ∈ G.stretchConditions r r' d) {y : S.Field Y}
    (hy : S.Restricts (G.left.collarCylinder _ (.inl rfl) ∘ Y.cylinderEnd (.mk h)) w₁ y) :
    S.Restricts Y.bdryIncl y d ∧
      S.bd w₁ ∈ S.boundaryConditions _ (G.left.collarRest _ (.inl rfl))
        (G.left.collarCylinder _ (.inl rfl) ∘ Y.cylinderEnd _)
        (G.left.collarCylinder _ (.inl rfl) ∘ Y.cylinderSide _) r y d ∧
      S.bd w₂ ∈ S.boundaryConditions _ (G.right.collarRest _ (.inr rfl))
        (G.right.collarCylinder _ (.inr rfl) ∘ Y.cylinderStart _)
        (G.right.collarCylinder _ (.inr rfl) ∘ Y.cylinderSide _) r' y d := by
  obtain ⟨hr, hr', hs⟩ := bd_mem_stretch_iff.1 hw
  have hs₁ := exists_restricts_side (L := .unit) ((G.left.isPL_collarCylinder (.mk h)
    (.inl rfl)).comp (Y.isPL_cylinderSide _)) hk (Icc_subset_Icc_right h'.le) rfl h₁ hs
  have e := G.rightIncl_comp_collarCylinder (J := .mk h') h.le rfl
  refine ⟨restricts_end (s := Y.bdry.cylinderEnd _) (.inr rfl) Y.isPL_bdryIncl hy hs₁ rfl,
    (bd_mem_collar_right_iff _).2 ⟨S.restricts_of_comp (G.left.isPL_collarRest _ _) h₁ hr, hy, hs₁⟩,
    (bd_mem_collar_left_iff _).2 ⟨S.restricts_of_comp (G.right.isPL_collarRest _ _) h₂ hr',
      S.restricts_of_comp ((G.right.isPL_collarCylinder _ _).comp (Y.isPL_cylinderStart _)) h₂ ?_,
      exists_restricts_side (L := .unit) ((G.right.isPL_collarCylinder _ _).comp
        (Y.isPL_cylinderSide _)) hk (Icc_subset_Icc_left h.le)
        (congrArg (· ∘ Y.cylinderSide _) e.symm) h₂ hs⟩⟩
  exact congrArg (· ∘ Y.cylinderStart _) e ▸ (S.restricts_comp h₁ hy :)

end PLBlob.GluedAlong
