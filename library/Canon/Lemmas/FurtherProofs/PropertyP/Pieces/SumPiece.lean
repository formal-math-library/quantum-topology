/-
Disjoint unions of pieces.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Glue
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Restrict
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Spin

/-!
# Disjoint unions of pieces

## Main definitions

* `FurtherProofs.PropertyP.Piece.IsSum l r`: a piece is the disjoint union of two others.
* `FurtherProofs.PropertyP.Piece.IsSum.elim`: functions on a disjoint union.

## Main results

* `FurtherProofs.PropertyP.Piece.exists_sum`: the disjoint union.
* `FurtherProofs.PropertyP.Piece.IsSum.isPart_elim`: embeddings of a disjoint union.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {L R X Y : Piece G q}

/-- The piece `X` is the disjoint union of `L` and `R`. -/
structure IsSum (l : L → X) (r : R → X) : Prop where
  left : IsEmbedding l
  right : IsEmbedding r
  disjoint : Disjoint (range l) (range r)
  mem_or (z : X) : z ∈ range l ∨ z ∈ range r

variable (L R) in
/-- **Disjoint unions** of pieces. -/
theorem exists_sum : ∃ (X : Piece G q) (l : L → X) (r : R → X), IsSum l r := by
  let P : Piece G q := L.restrict ⊥ fun _ x hx => hx
  have hP : IsEmpty P := ⟨fun x : (⊥ : Opens L) => x.2⟩
  obtain ⟨X, l, r, hl, hr, -, h, hX⟩ := exists_glue (P := P) (L := L) (R := R)
    (j := fun x => hP.elim x) (k := fun x => hP.elim x) (t := fun x => hP.elim x)
    ⟨fun x => hP.elim x, fun x => hP.elim x, fun _ x => hP.elim x, fun _ x => hP.elim x⟩
    ⟨fun x => hP.elim x, fun x => hP.elim x, fun _ x => hP.elim x, fun _ x => hP.elim x⟩
    (by simp [image_eq_empty.2 (eq_empty_of_isEmpty _)])
    (by simp [image_eq_empty.2 (eq_empty_of_isEmpty _)])
  exact ⟨X, l, r, hl, hr, disjoint_range_iff.2 fun x y hxy => hP.elim (h x y hxy).choose, hX⟩

/-- The derivative of a map at points of an embedded piece. -/
theorem IsEmbedding.mfderiv_eq_of_comp_eq {j : L → X} (hj : IsEmbedding j) {F : X → Y}
    (hF : ContMDiff (𝓡 4) (𝓡 4) ∞ F) {f : L → Y} (h : ∀ x, F (j x) = f x) (i : Fin 4) (x : L) :
    (mfderiv (𝓡 4) (𝓡 4) F (j x) (X.frame i (j x)) : EuclideanSpace ℝ (Fin 4)) =
      mfderiv (𝓡 4) (𝓡 4) f x (L.frame i x) := by
  rw [← hj.mfderiv_frame, ← show F ∘ j = f from funext h]
  exact (mfderiv_comp_apply x ((hF _).mdifferentiableAt (by simp))
    ((hj.contMDiff _).mdifferentiableAt (by simp)) _).symm

namespace IsSum

variable {l : L → X} {r : R → X} (h : IsSum l r) {Q : Type}

/-- A function on a disjoint union. -/
def elim (F : L → Q) (F' : R → Q) (z : X) : Q := by
  classical
  exact if hz : z ∈ range l then F hz.choose else F' ((h.mem_or z).resolve_left hz).choose

@[simp] theorem elim_left (F : L → Q) (F' : R → Q) (x : L) : h.elim F F' (l x) = F x := by
  have h1 : l x ∈ range l := mem_range_self x
  rw [elim, dif_pos h1, h.left.injective h1.choose_spec]

@[simp] theorem elim_right (F : L → Q) (F' : R → Q) (y : R) : h.elim F F' (r y) = F' y := by
  have h1 : r y ∉ range l := fun h1 => disjoint_left.1 h.disjoint h1 (mem_range_self y)
  have h2 := (h.mem_or (r y)).resolve_left h1
  rw [elim, dif_neg h1, h.right.injective h2.choose_spec]

theorem elim_smul (F : L → Q) (F' : R → Q) {g : G} {φ : Q → Q} (hF : ∀ x, F (g • x) = φ (F x))
    (hF' : ∀ y, F' (g • y) = φ (F' y)) (z : X) : h.elim F F' (g • z) = φ (h.elim F F' z) := by
  rcases h.mem_or z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [← h.left.map_smul, elim_left, elim_left, hF]
  · rw [← h.right.map_smul, elim_right, elim_right, hF']

/-- Families of functions on a disjoint union. -/
theorem contMDiff_elim_prod {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [TopologicalSpace Q] [ChartedSpace H Q]
    {f : ℝ × L → Q} {f' : ℝ × R → Q} (hf : ContMDiff (𝓘(ℝ).prod (𝓡 4)) J ∞ f)
    (hf' : ContMDiff (𝓘(ℝ).prod (𝓡 4)) J ∞ f') : ContMDiff (𝓘(ℝ).prod (𝓡 4)) J ∞
      fun p : ℝ × X => h.elim (fun x => f (p.1, x)) (fun y => f' (p.1, y)) p.2 := fun ⟨t, z⟩ => by
  rcases h.mem_or z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · refine (((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap
      (h.left.isLocalDiffeomorph x)).contMDiffAt_comp_iff.1 ((hf (t, x)).congr_of_eventuallyEq
        (.of_forall fun p => ?_))
    exact h.elim_left (fun x => f (p.1, x)) (fun y => f' (p.1, y)) p.2
  · refine (((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap
      (h.right.isLocalDiffeomorph y)).contMDiffAt_comp_iff.1 ((hf' (t, y)).congr_of_eventuallyEq
        (.of_forall fun p => ?_))
    exact h.elim_right (fun x => f (p.1, x)) (fun y => f' (p.1, y)) p.2

theorem contMDiff_elim {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [TopologicalSpace Q] [ChartedSpace H Q]
    {f : L → Q} {f' : R → Q} (hf : ContMDiff (𝓡 4) J ∞ f) (hf' : ContMDiff (𝓡 4) J ∞ f') :
    ContMDiff (𝓡 4) J ∞ (h.elim f f') :=
  (h.contMDiff_elim_prod (hf.comp contMDiff_snd) (hf'.comp contMDiff_snd)).comp
    (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)

variable {f : L → Y} {g : R → Y}

/-- **Maps on a disjoint union.** -/
theorem isPart_elim (hf : IsPart f) (hg : IsPart g) (hfg : Disjoint (range f) (range g)) :
    IsPart (h.elim f g) := by
  have h1 : ContMDiff (𝓡 4) (𝓡 4) ∞ (h.elim f g) := h.contMDiff_elim hf.contMDiff hg.contMDiff
  refine ⟨fun z z' hz => ?_, h1, fun a => h.elim_smul f g (hf.map_smul a) (hg.map_smul a),
    fun z => ?_⟩
  · rcases h.mem_or z with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> rcases h.mem_or z' with ⟨x', rfl⟩ | ⟨y', rfl⟩ <;>
      simp only [elim_left, elim_right] at hz
    · rw [hf.injective hz]
    · exact absurd hz (disjoint_range_iff.1 hfg x y')
    · exact absurd hz.symm (disjoint_range_iff.1 hfg x' y)
    · rw [hg.injective hz]
  · rcases h.mem_or z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨A, hA, hA'⟩ := hf.exists_matrix x
      refine ⟨A, hA, fun i => (h.left.mfderiv_eq_of_comp_eq h1 (h.elim_left f g) i x).trans ?_⟩
      rw [elim_left]
      exact hA' i
    · obtain ⟨A, hA, hA'⟩ := hg.exists_matrix y
      refine ⟨A, hA, fun i => (h.right.mfderiv_eq_of_comp_eq h1 (h.elim_right f g) i y).trans ?_⟩
      rw [elim_right]
      exact hA' i

include h in
/-- Open parts of a disjoint union. -/
theorem restrict {U : Opens X} (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) {V : Opens L}
    (hV : ∀ (g : G), ∀ x ∈ V, g • x ∈ V) {W : Opens R} (hW : ∀ (g : G), ∀ x ∈ W, g • x ∈ W)
    (h₁ : ∀ x, x ∈ V ↔ l x ∈ U) (h₂ : ∀ x, x ∈ W ↔ r x ∈ U) :
    IsSum (L := L.restrict V hV) (R := R.restrict W hW) (X := X.restrict U hU)
      (fun x : V => (⟨l x, (h₁ x).1 x.2⟩ : U)) fun x : W => (⟨r x, (h₂ x).1 x.2⟩ : U) where
  left := isEmbedding_codRestrict (h.left.comp (isEmbedding_val V hV)) U hU _
  right := isEmbedding_codRestrict (h.right.comp (isEmbedding_val W hW)) U hU _
  disjoint := disjoint_range_iff.2 fun x y hxy => disjoint_range_iff.1 h.disjoint
    (Subtype.val (p := (· ∈ V)) x) (Subtype.val (p := (· ∈ W)) y) (congrArg Subtype.val hxy)
  mem_or := fun z : U => by
    rcases h.mem_or z with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact .inl ⟨(⟨x, (h₁ x).2 (hx ▸ z.2)⟩ : V), Subtype.ext hx⟩
    · exact .inr ⟨(⟨x, (h₂ x).2 (hx ▸ z.2)⟩ : W), Subtype.ext hx⟩

/-- Changes of the frame of a disjoint union. -/
def spinTurn (T : SpinTurn L) (T' : SpinTurn R) : SpinTurn X where
  left := h.elim T.left T'.left
  right := h.elim T.right T'.right
  path p := h.elim (fun x => T.path (p.1, x)) (fun y => T'.path (p.1, y)) p.2
  contMDiff_left := h.contMDiff_elim T.contMDiff_left T'.contMDiff_left
  contMDiff_right := h.contMDiff_elim T.contMDiff_right T'.contMDiff_right
  contMDiff_path i j := (h.contMDiff_elim_prod (T.contMDiff_path i j)
    (T'.contMDiff_path i j)).congr fun ⟨t, z⟩ => by
      rcases h.mem_or z with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> simp
  norm_left z := by
    rcases h.mem_or z with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> simp [T.norm_left, T'.norm_left]
  norm_right z := by
    rcases h.mem_or z with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> simp [T.norm_right, T'.norm_right]
  det_ne_zero := fun ⟨t, z⟩ => by
    rcases h.mem_or z with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> simp [T.det_ne_zero, T'.det_ne_zero]
  left_smul a := h.elim_smul (φ := id) _ _ (T.left_smul a) (T'.left_smul a)
  right_smul a := h.elim_smul (φ := id) _ _ (T.right_smul a) (T'.right_smul a)
  path_smul a t z := h.elim_smul (φ := id) (fun x => T.path (t, x)) (fun y => T'.path (t, y))
    (T.path_smul a t) (T'.path_smul a t) z
  path_zero z := by
    rcases h.mem_or z with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> simp [T.path_zero, T'.path_zero]

/-- Maps on a disjoint union respect complex structures if they do so on both parts. -/
theorem carriesField_elim (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f) (hg : ContMDiff (𝓡 4) (𝓡 4) ∞ g)
    {s : X → ℍ[ℝ]} {s' : Y → ℍ[ℝ]} (hfs : CarriesField f (fun x => s (l x)) s')
    (hgs : CarriesField g (fun y => s (r y)) s') : CarriesField (h.elim f g) s s' := by
  obtain ⟨T, hT, hTs⟩ := hfs
  obtain ⟨T', hT', hTs'⟩ := hgs
  have h1 : ContMDiff (𝓡 4) (𝓡 4) ∞ (h.elim f g) := h.contMDiff_elim hf hg
  refine ⟨h.spinTurn T T', fun i z => ?_, fun z => ?_⟩
  · rcases h.mem_or z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · refine (h.left.mfderiv_eq_of_comp_eq h1 (h.elim_left f g) i x).trans ?_
      rw [h.elim_left f g]
      simp only [SpinTurn.matrix, spinTurn, elim_left]
      exact hT i x
    · refine (h.right.mfderiv_eq_of_comp_eq h1 (h.elim_right f g) i y).trans ?_
      rw [h.elim_right f g]
      simp only [SpinTurn.matrix, spinTurn, elim_right]
      exact hT' i y
  · rcases h.mem_or z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · simpa [spinTurn] using hTs x
    · simpa [spinTurn] using hTs' y

end IsSum

end FurtherProofs.PropertyP.Piece
