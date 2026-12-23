/-
Transfers between spheres carry the balls of the operations to one another.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.SphereCylinder

/-!
# Balls between arbitrary spheres

The balls of the compositions, the Gray product and the crossing may be drawn between any spheres
with charts on the right pictures. Transfers between the spheres carry every such ball to every
other one with the same picture, so its class is determined by its three spheres.

## Main results

* `FurtherTheory.BallTransfer.vcomp`, `FurtherTheory.BallTransfer.hcomp`,
  `FurtherTheory.BallTransfer.box`: the balls of the three compositions.
* `FurtherTheory.BallTransfer.crossing`: the cubes of a crossing.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory DefectTQFT

namespace FurtherTheory.BallTransfer

universe u

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {S T N S' T' N' : DefectObj D}

/-- Transfers commute with the balls of vertical composition. -/
theorem vcomp (hglyph : glyph.IsLineOrTurn) {f g : SurfaceWord A.data a b}
    {X Y V : StepSequence G f g}
    {ψS : S.complex.PictureIso cubeBoundary (sphereMark glyph X Y) fun q => [cubeOutward q]}
    {ψT : T.complex.PictureIso cubeBoundary (sphereMark glyph Y V) fun q => [cubeOutward q]}
    {ψ : N.complex.PictureIso cubeBoundary (sphereMark glyph X V) fun q => [cubeOutward q]}
    {ψS' : S'.complex.PictureIso cubeBoundary (sphereMark glyph X Y) fun q => [cubeOutward q]}
    {ψT' : T'.complex.PictureIso cubeBoundary (sphereMark glyph Y V) fun q => [cubeOutward q]}
    {ψ' : N'.complex.PictureIso cubeBoundary (sphereMark glyph X V) fun q => [cubeOutward q]}
    {W : DefectBordism (S.tensor T) N} {W' : DefectBordism (S'.tensor T') N'}
    (hW : W.IsBallWithHoles (vcompMark glyph X Y V) ![1, 1, 2] ψ ψS 0 ψT (Pi.single 2 1))
    (hW' : W'.IsBallWithHoles (vcompMark glyph X Y V) ![1, 1, 2] ψ' ψS' 0 ψT' (Pi.single 2 1))
    {t : N ⟶ N'} {t₁ : S ⟶ S'} {t₂ : T ⟶ T'}
    (ht : IsSphereTransfer (sphereMark glyph X V) (fun x => (ψ.toHomeomorph x).1)
      (fun x => (ψ'.toHomeomorph x).1) t)
    (h₁ : IsSphereTransfer (sphereMark glyph X Y) (fun x => (ψS.toHomeomorph x).1)
      (fun x => (ψS'.toHomeomorph x).1) t₁)
    (h₂ : IsSphereTransfer (sphereMark glyph Y V) (fun x => (ψT.toHomeomorph x).1)
      (fun x => (ψT'.toHomeomorph x).1) t₂) :
    W.toHom ≫ t = (t₁ ⊗ₘ t₂) ≫ W'.toHom := by
  obtain ⟨η, hη₀, hη, hm⟩ := exists_hasMargin (glyph := glyph) [X, Y, V]
  have hX := hm η le_rfl X (by simp)
  have hY := hm η le_rfl Y (by simp)
  have hV := hm η le_rfl V (by simp)
  obtain ⟨F, hF, hn⟩ := hW.exists_isFrameNormal_vcomp glyph hglyph hη₀ hη hX hY hV
  obtain ⟨F', hF', hn'⟩ := hW'.exists_isFrameNormal_vcomp glyph hglyph hη₀ hη hX hY hV
  obtain rfl : F' = F := Homeomorph.ext fun q => (hF' q).trans (hF q).symm
  obtain ⟨ι, hι, eι⟩ := exists_scaledBox (Pi.single 2 2) one_pos
  have eι' : ∀ p, ι p = p + Pi.single 2 2 := fun p =>
    (eι p).trans (funext fun i => by simp only [Pi.add_apply]; ring)
  refine IsSphereTransfer.comp_eq_tensor_comp hglyph (ψ₁ := ψS) (ψ₁' := ψS') (ψ₂ := ψT)
    (ψ₂' := ψT') (ι₁ := Homeomorph.refl _) (ι₂ := ι)
    (by simpa only [Homeomorph.refl_apply, id_eq, eι'] using hn)
    (by simpa only [Homeomorph.refl_apply, id_eq, eι'] using hn')
    ⟨IsPiecewiseAffine.id, IsPiecewiseAffine.id, fun _ _ _ _ => Iff.rfl⟩ (.of_axisBox hι)
    (fun p hp => ?_) (fun p hp => ?_) (fun p q hp hq e => ?_) ht h₁ h₂
  all_goals simp only [Homeomorph.refl_apply, id_eq, eι'] at *
  · obtain ⟨hb, -, hm', -⟩ := besidePart_cube 2 (sphereCell glyph X Y) (sphereCell glyph Y V) hp
    refine ⟨⟨fun i => (hp i).1, fun i => (hp i).2.trans ?_⟩, fun h => ⟨hb h, ?_⟩⟩
    · fin_cases i <;> norm_num
    · exact hm'.trans (congrArg (sphereMark glyph _ _)
        (cubeClamp_of_mem ⟨fun i => (hp i).1, fun i => (hp i).2⟩))
  · obtain ⟨-, hb, -, hm'⟩ := besidePart_cube 2 (sphereCell glyph X Y) (sphereCell glyph Y V) hp
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun h => ⟨hb h, ?_⟩⟩
    · have := (hp i).1
      fin_cases i <;> simp at this ⊢ <;> linarith
    · have := (hp i).2
      fin_cases i <;> simp at this ⊢ <;> linarith
    · exact hm'.trans (congrArg (sphereMark glyph _ _)
        (cubeClamp_of_mem ⟨fun i => (hp i).1, fun i => (hp i).2⟩))
  · have := congrFun e 2
    simp at this
    linarith [(hp 2).2, (hq 2).1]

/-- Along a grid of cells and a time of two columns that reads the composites at the bottom and
at the top, every ball of horizontal composition is in normal form in two cells side by side. -/
theorem isFrameNormal_hcomp (hglyph : glyph.IsLineOrTurn) {f g h : SurfaceWord A.data a b}
    {X X' : StepSequence G f g} {Y Y' : StepSequence G g h} {η : ℝ}
    {ψS : S.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q]}
    {ψT : T.complex.PictureIso cubeBoundary (sphereMark glyph Y Y') fun q => [cubeOutward q]}
    {ψ : N.complex.PictureIso cubeBoundary (sphereMark glyph (X.comp Y) (X'.comp Y'))
      fun q => [cubeOutward q]}
    {W : DefectBordism (S.tensor T) N}
    (hW : W.IsBallWithHoles (hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y'))
      ![1, 2, 1] ψ ψS (Pi.single 1 1) ψT 0)
    (hη₀ : 0 < η) (hη : η ≤ 1 / 4) (hX : X.HasMargin glyph η) (hX' : X'.HasMargin glyph η)
    (hY : Y.HasMargin glyph η) (hY' : Y'.HasMargin glyph η) {τ : ℝ × ℝ → ℝ}
    (hτ : IsColumnTime 1 τ)
    (bottom : ∀ x y z, z ≤ 1 / 4 →
      (X.comp Y).drawing glyph x y = X.columns glyph Y x (τ (y, z)))
    (top : ∀ x y z, 3 / 4 ≤ z →
      (X'.comp Y').drawing glyph x y = X'.columns glyph Y' x (τ (y, z)))
    (hτz : ∀ y z z', (z ≤ 1 / 4 ∧ z' ≤ 1 / 4) ∨ (3 / 4 ≤ z ∧ 3 / 4 ≤ z') → τ (y, z) = τ (y, z'))
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hτy : ∀ z, τ (y₀, z) ≤ 0 ∧ 3 ≤ τ (1 - y₀, z))
    {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    (hFq : ∀ q, F q = gridPoint (cellCoord η) τ (cellCoord η) q) :
    IsFrameNormal W.toHom (fun x => (ψ.toHomeomorph x).1)
      (sphereMark glyph (X.comp Y) (X'.comp Y')) F 0 ![1, 3, 1]
      (besideMark 1 0 (sphereCell glyph Y Y') (sphereCell glyph X X'))
      (besidePart 1 0 offCube offCube)
      (tensorPlace (fun x => (ψS.toHomeomorph x).1 + Pi.single 1 2)
        fun x => (ψT.toHomeomorph x).1) := by
  have ha := isLineCoord_cellCoord hη₀ hη
  obtain ⟨F₀, hF₀, hF₀q⟩ := exists_gridFrame one_pos one_pos ha hτ ha
  have hF := (Homeomorph.ext fun q => (hF₀q q).trans (hFq q).symm : F₀ = F) ▸ hF₀
  have e3 : (![1, 2 * ((1 : ℕ) : ℝ) + 1, 1] : Fin 3 → ℝ) = ![1, 3, 1] := by norm_num
  rw [e3] at hF
  obtain ⟨δ, hδ₀, d₃, hflat, hbd⟩ :=
    exists_flat_hcompCells glyph hη₀ hη hX hX' hY hY' hτ bottom top hτz hy₀ hτy hFq
  obtain ⟨κ, hκA, hκ⟩ := exists_cellScale
  have hκi : ∀ r i, innerCoord (κ r i) = r i := fun r i => by
    simp only [hκ, innerCoord]; ring
  have elo : κ 0 = fun _ => 1 / 4 := funext fun i => by simp [hκ]; norm_num
  have ehi : κ ![1, 3, 1] = ![3 / 4, 7 / 4, 3 / 4] := funext fun i => by
    fin_cases i <;> simp [hκ] <;> norm_num
  have hmark := hcompMark_cellScale glyph X X' Y Y' hκ
  have hball := hW.isFrameNormal
    (isRegularPicture_hcompMark glyph hglyph X X' Y Y' _) (hF.trans_axisBox hκA elo ehi)
    (fun i => by norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun p hp i => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> fin_cases i <;> simp <;> norm_num)
    (hcompMark_boxClamp glyph X X' Y Y') hδ₀ (by linarith) (isSphereDiagram_of_eqOn glyph hglyph
      (by simpa only [Homeomorph.trans_apply, hmark] using hflat)
      (by simpa only [Homeomorph.trans_apply, hmark] using hbd))
    (by simpa only [Homeomorph.trans_apply, hmark] using hbd)
  obtain ⟨ι, ι₁, ι₂, hι⟩ := exists_axisMap (g := fun _ => innerCoord)
    (fun _ => (IsPiecewiseAffine.id.const_mul (2 : ℝ)).sub (IsPiecewiseAffine.const (1 / 2 : ℝ)))
    (fun _ x y h => by simp only [innerCoord]; linarith)
    fun _ y => ⟨(y + 1 / 2) / 2, by simp only [innerCoord]; ring⟩
  have hικ : ∀ r, ι (κ r) = r := fun r => funext fun i => by rw [hι, hκi]
  have hιq : ∀ q, κ (ι q) = q := fun q => funext fun i => by
    simp only [hκ, hι, innerCoord]; ring
  have hplace : ∀ (o q : Fin 3 → ℝ), ι (holePlace o q) = fun i => 2 * o i + q i := fun o q =>
    funext fun i => by simp only [hι, holePlace, innerCoord]; ring
  have := hball.axis (G' := besideMark 1 0 (sphereCell glyph Y Y') (sphereCell glyph X X'))
    (R' := besidePart 1 0 offCube offCube) (lo' := 0) (hi' := ![1, 3, 1])
    (π' := tensorPlace (fun x => (ψS.toHomeomorph x).1 + Pi.single 1 2)
      fun x => (ψT.toHomeomorph x).1)
    ⟨ι₁, ι₂, fun _ => innerCoord, fun _ x y h => by simp only [innerCoord]; linarith, hι⟩
    (by rw [← elo, hικ]) (by rw [← ehi, hικ]) (fun r => by rw [← hmark, hιq]) (fun r => ?_)
    fun x => ?_
  · rwa [show (F.trans κ).trans ι = F from Homeomorph.ext fun q => hικ (F q)] at this
  · simp only [holesComplement, besidePart, mem_ofPred_eq, List.forall_mem_cons,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, offCube, Pi.zero_apply,
      sub_zero, Pi.sub_apply, Nat.cast_zero, mul_zero, zero_add, hι, innerCoord]
    constructor
    · rintro (⟨h, i, hi⟩ | ⟨h, i, hi⟩)
      · refine ⟨⟨i, ?_⟩, ⟨1, .inr (by linarith)⟩⟩
        fin_cases i <;> simp at hi ⊢ <;> grind
      · refine ⟨⟨1, .inl (by simp; linarith)⟩, ⟨i, ?_⟩⟩
        rcases hi with hi | hi
        exacts [.inl (by linarith), .inr (by linarith)]
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      by_cases h : 3 / 2 ≤ 2 * r 1 - 1 / 2
      · refine .inl ⟨h, i, ?_⟩
        fin_cases i <;> simp at hi ⊢ <;> grind
      · refine .inr ⟨not_le.1 h, j, ?_⟩
        rcases hj with hj | hj
        exacts [.inl (by linarith), .inr (by linarith)]
  · rcases exists_tensor_point _ _ x with ⟨y, hy⟩ | ⟨y, hy⟩
    · rw [tensorPlace_left y x hy, tensorPlace_left y x hy, hplace]
      funext i
      fin_cases i <;> simp; ring
    · rw [tensorPlace_right y x hy, tensorPlace_right y x hy, hplace]
      funext i
      simp

/-- Transfers commute with the balls of horizontal composition. -/
theorem hcomp (hglyph : glyph.IsLineOrTurn) {f g h : SurfaceWord A.data a b}
    {X X' : StepSequence G f g} {Y Y' : StepSequence G g h}
    {ψS : S.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q]}
    {ψT : T.complex.PictureIso cubeBoundary (sphereMark glyph Y Y') fun q => [cubeOutward q]}
    {ψ : N.complex.PictureIso cubeBoundary (sphereMark glyph (X.comp Y) (X'.comp Y'))
      fun q => [cubeOutward q]}
    {ψS' : S'.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q]}
    {ψT' : T'.complex.PictureIso cubeBoundary (sphereMark glyph Y Y') fun q => [cubeOutward q]}
    {ψ' : N'.complex.PictureIso cubeBoundary (sphereMark glyph (X.comp Y) (X'.comp Y'))
      fun q => [cubeOutward q]}
    {W : DefectBordism (S.tensor T) N} {W' : DefectBordism (S'.tensor T') N'}
    (hW : W.IsBallWithHoles (hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y'))
      ![1, 2, 1] ψ ψS (Pi.single 1 1) ψT 0)
    (hW' : W'.IsBallWithHoles (hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y'))
      ![1, 2, 1] ψ' ψS' (Pi.single 1 1) ψT' 0)
    {t : N ⟶ N'} {t₁ : S ⟶ S'} {t₂ : T ⟶ T'}
    (ht : IsSphereTransfer (sphereMark glyph (X.comp Y) (X'.comp Y'))
      (fun x => (ψ.toHomeomorph x).1) (fun x => (ψ'.toHomeomorph x).1) t)
    (h₁ : IsSphereTransfer (sphereMark glyph X X') (fun x => (ψS.toHomeomorph x).1)
      (fun x => (ψS'.toHomeomorph x).1) t₁)
    (h₂ : IsSphereTransfer (sphereMark glyph Y Y') (fun x => (ψT.toHomeomorph x).1)
      (fun x => (ψT'.toHomeomorph x).1) t₂) :
    W.toHom ≫ t = (t₁ ⊗ₘ t₂) ≫ W'.toHom := by
  obtain ⟨η, hη₀, hη, hm⟩ := exists_hasMargin (glyph := glyph) [X, X']
  obtain ⟨η', hη'₀, -, hm'⟩ := exists_hasMargin (glyph := glyph) [Y, Y']
  have hlt' : 0 < min η η' := lt_min hη₀ hη'₀
  have h4 : min η η' ≤ 1 / 4 := (min_le_left _ _).trans hη
  obtain ⟨τ, hτ, bottom, top, hτz, -, y₀, hy₀, hτy⟩ :=
    StepSequence.exists_hcompTime glyph X X' Y Y'
  have ha := isLineCoord_cellCoord hlt' h4
  obtain ⟨F, -, hFq⟩ := exists_gridFrame one_pos one_pos ha hτ ha
  have hX := hm _ (min_le_left _ η') X (by simp)
  have hX' := hm _ (min_le_left _ η') X' (by simp)
  have hY := hm' _ (min_le_right η _) Y (by simp)
  have hY' := hm' _ (min_le_right η _) Y' (by simp)
  have hn := isFrameNormal_hcomp hglyph hW hlt' h4 hX hX' hY hY' hτ bottom top hτz hy₀ hτy hFq
  have hn' := isFrameNormal_hcomp hglyph hW' hlt' h4 hX hX' hY hY' hτ bottom top hτz hy₀ hτy hFq
  obtain ⟨ι, hι, eι⟩ := exists_scaledBox (Pi.single 1 2) one_pos
  have eι' : ∀ p, ι p = p + Pi.single 1 2 := fun p =>
    (eι p).trans (funext fun i => by simp only [Pi.add_apply]; ring)
  refine IsSphereTransfer.comp_eq_tensor_comp hglyph (ψ₁ := ψS) (ψ₁' := ψS') (ψ₂ := ψT)
    (ψ₂' := ψT') (ι₁ := ι) (ι₂ := Homeomorph.refl _)
    (by simpa only [Homeomorph.refl_apply, id_eq, eι'] using hn)
    (by simpa only [Homeomorph.refl_apply, id_eq, eι'] using hn')
    (.of_axisBox hι) ⟨IsPiecewiseAffine.id, IsPiecewiseAffine.id, fun _ _ _ _ => Iff.rfl⟩
    (fun p hp => ?_) (fun p hp => ?_) (fun p q hp hq e => ?_) ht h₁ h₂
  all_goals simp only [Homeomorph.refl_apply, id_eq, eι'] at *
  · obtain ⟨-, hb, -, hv⟩ := besidePart_cube 1 (sphereCell glyph Y Y') (sphereCell glyph X X') hp
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun h => ⟨hb h, ?_⟩⟩
    · have := (hp i).1
      fin_cases i <;> simp at this ⊢ <;> linarith
    · have := (hp i).2
      fin_cases i <;> simp at this ⊢ <;> linarith
    · exact hv.trans (congrArg (sphereMark glyph _ _)
        (cubeClamp_of_mem ⟨fun i => (hp i).1, fun i => (hp i).2⟩))
  · obtain ⟨hb, -, hv, -⟩ := besidePart_cube 1 (sphereCell glyph Y Y') (sphereCell glyph X X') hp
    refine ⟨⟨fun i => (hp i).1, fun i => (hp i).2.trans ?_⟩, fun h => ⟨hb h, ?_⟩⟩
    · fin_cases i <;> norm_num
    · exact hv.trans (congrArg (sphereMark glyph _ _)
        (cubeClamp_of_mem ⟨fun i => (hp i).1, fun i => (hp i).2⟩))
  · have := congrFun e 1
    simp at this
    linarith [(hp 1).1, (hq 1).2]

/-- Transfers commute with the balls of the Gray product. -/
theorem box (hglyph : glyph.IsLineOrTurn) {f f' : SurfaceWord A.data a b}
    {g g' : SurfaceWord A.data b c} {X X' : StepSequence G f f'} {Y Y' : StepSequence G g g'}
    {ψS : S.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q]}
    {ψT : T.complex.PictureIso cubeBoundary (sphereMark glyph Y Y') fun q => [cubeOutward q]}
    {ψ : N.complex.PictureIso cubeBoundary (sphereMark glyph (X.box Y) (X'.box Y'))
      fun q => [cubeOutward q]}
    {ψS' : S'.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q]}
    {ψT' : T'.complex.PictureIso cubeBoundary (sphereMark glyph Y Y') fun q => [cubeOutward q]}
    {ψ' : N'.complex.PictureIso cubeBoundary (sphereMark glyph (X.box Y) (X'.box Y'))
      fun q => [cubeOutward q]}
    {W : DefectBordism (S.tensor T) N} {W' : DefectBordism (S'.tensor T') N'}
    (hW : W.IsBallWithHoles (boxMark glyph X X' Y Y') ![2, 2, 1] ψ ψS
      (Pi.single 0 1 + Pi.single 1 1) ψT 0)
    (hW' : W'.IsBallWithHoles (boxMark glyph X X' Y Y') ![2, 2, 1] ψ' ψS'
      (Pi.single 0 1 + Pi.single 1 1) ψT' 0)
    {t : N ⟶ N'} {t₁ : S ⟶ S'} {t₂ : T ⟶ T'}
    (ht : IsSphereTransfer (sphereMark glyph (X.box Y) (X'.box Y'))
      (fun x => (ψ.toHomeomorph x).1) (fun x => (ψ'.toHomeomorph x).1) t)
    (h₁ : IsSphereTransfer (sphereMark glyph X X') (fun x => (ψS.toHomeomorph x).1)
      (fun x => (ψS'.toHomeomorph x).1) t₁)
    (h₂ : IsSphereTransfer (sphereMark glyph Y Y') (fun x => (ψT.toHomeomorph x).1)
      (fun x => (ψT'.toHomeomorph x).1) t₂) :
    W.toHom ≫ t = (t₁ ⊗ₘ t₂) ≫ W'.toHom := by
  obtain ⟨B, hB⟩ := exists_isBlockBands
  obtain ⟨V, Sc, hc⟩ := exists_isBoxChart glyph hB X Y
  obtain ⟨V', Sc', hc'⟩ := exists_isBoxChart glyph hB X' Y'
  obtain ⟨Φ, -, -, -, -, c₀, hc₀, hc₈, hbox⟩ := hc.exists_isFrameNormal glyph hglyph hB hc'
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := c₀) (by linarith)
  obtain ⟨-, hn⟩ := hbox c₀ hc₀ le_rfl σ hσA hσ
  obtain ⟨ι₁, hι₁, eι₁⟩ := exists_scaledBox
    (fun i => (Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ℝ) i + 1 / 4) one_half_pos
  obtain ⟨ι₂, hι₂, eι₂⟩ := exists_scaledBox (fun _ : Fin 3 => (1 / 4 : ℝ)) one_half_pos
  have e₁ : ∀ p, ι₁ p = holePlace (Pi.single 0 1 + Pi.single 1 1) p := fun p =>
    (eι₁ p).trans (funext fun i => by simp [holePlace]; ring)
  have e₂ : ∀ p, ι₂ p = holePlace 0 p := fun p =>
    (eι₂ p).trans (funext fun i => by simp [holePlace]; ring)
  refine IsSphereTransfer.comp_eq_tensor_comp hglyph (ψ₁ := ψS) (ψ₁' := ψS') (ψ₂ := ψT)
    (ψ₂' := ψT') (ι₁ := ι₁) (ι₂ := ι₂) (by simpa only [e₁, e₂] using hn _ _ _ _ hW)
    (by simpa only [e₁, e₂] using hn _ _ _ _ hW') (.of_axisBox hι₁) (.of_axisBox hι₂)
    (fun p hp => ?_) (fun p hp => ?_) (fun p q hp hq e => ?_) ht h₁ h₂
  all_goals simp only [e₁, e₂] at *
  all_goals have hp' : p ∈ Icc (fun _ : Fin 3 => (-1 / 2 : ℝ)) fun _ => 3 / 2 :=
    ⟨fun i => by linarith [(hp i).1], fun i => by linarith [(hp i).2]⟩
  · refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun h => ⟨⟨hp, ?_⟩, ?_⟩⟩
    · have := (hp i).1
      fin_cases i <;> simp [holePlace] at this ⊢ <;> linarith
    · have := (hp i).2
      fin_cases i <;> simp [holePlace] at this ⊢ <;> linarith
    · obtain ⟨i, hi⟩ := h (Pi.single 0 1 + Pi.single 1 1) (by simp)
      refine ⟨i, hi.imp (fun h => ?_) fun h => ?_⟩ <;> simp only [holePlace] at h <;>
        linarith [(hp i).1, (hp i).2]
    · exact (boxMark_holePlace glyph X X' Y Y' hp').1.trans (congrArg (sphereMark glyph _ _)
        (cubeClamp_of_mem ⟨fun i => (hp i).1, fun i => (hp i).2⟩))
  · refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun h => ⟨⟨hp, ?_⟩, ?_⟩⟩
    · have := (hp i).1
      fin_cases i <;> simp [holePlace] at this ⊢ <;> linarith
    · have := (hp i).2
      fin_cases i <;> simp [holePlace] at this ⊢ <;> linarith
    · obtain ⟨i, hi⟩ := h 0 (by simp)
      refine ⟨i, hi.imp (fun h => ?_) fun h => ?_⟩ <;> simp [holePlace] at h <;>
        linarith [(hp i).1, (hp i).2]
    · exact (boxMark_holePlace glyph X X' Y Y' hp').2.trans (congrArg (sphereMark glyph _ _)
        (cubeClamp_of_mem ⟨fun i => (hp i).1, fun i => (hp i).2⟩))
  · have := congrFun e 1
    simp [holePlace] at this
    linarith [(hp 1).1, (hq 1).2]

/-- A transfer carries every cube of a crossing to every other one. -/
theorem crossing (hglyph : glyph.IsLineOrTurn) {f f' : SurfaceWord A.data a b}
    {g g' : SurfaceWord A.data b c} {X : StepSequence G f f'} {Y : StepSequence G g g'}
    {ψ : N.complex.PictureIso cubeBoundary
      (sphereMark glyph ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))
        ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g')))))
      fun q => [cubeOutward q]}
    {ψ' : N'.complex.PictureIso cubeBoundary
      (sphereMark glyph ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))
        ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g')))))
      fun q => [cubeOutward q]}
    {W : DefectBordism (DefectObj.empty D) N} {W' : DefectBordism (DefectObj.empty D) N'}
    (hW : W.IsBall (crossingMark glyph X Y) ![2, 2, 1] ψ)
    (hW' : W'.IsBall (crossingMark glyph X Y) ![2, 2, 1] ψ') {t : N ⟶ N'}
    (ht : IsSphereTransfer
      (sphereMark glyph ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))
        ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g')))))
      (fun x => (ψ.toHomeomorph x).1) (fun x => (ψ'.toHomeomorph x).1) t) :
    W.toHom ≫ t = W'.toHom := by
  obtain ⟨δ₀, h0, h1, hδ₀⟩ := exists_crossingMovie glyph hglyph X Y
  obtain ⟨h, E, T, hM, hreg, hflat, hbd, hst, hsh, hlev, hkeep, hbox, U, hU, hUs⟩ :=
    hδ₀ δ₀ h0 le_rfl
  have hsize : ∀ i, (0 : ℝ) < (![2, 2, 1] : Fin 3 → ℝ) i := fun i => by fin_cases i <;> norm_num
  have hempty : ∀ x : (DefectObj.empty D).complex.Space, False := fun x => by
    have := x.2.2.2.1
    simp [DefectObj.empty, StratifiedComplex.empty, StratifiedComplex.faces] at this
  have normal : ∀ {M : DefectObj D} {χ : M.complex.PictureIso cubeBoundary
      (sphereMark glyph ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))
        ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g')))))
      fun q => [cubeOutward q]} {V : DefectBordism (DefectObj.empty D) M},
      V.IsBall (crossingMark glyph X Y) ![2, 2, 1] χ →
      IsNormal V.toHom δ₀ (fun x => (χ.toHomeomorph x).1) (Icc 0 1)
        (movieMark 1 (crossCells glyph X Y) crossTime h E) fun _ => 0 := by
    intro M χ V hV
    obtain ⟨e, e', he, hstr, hV'⟩ := hV.exists_isPictured hsize
      (isTame_crossingMark glyph hglyph X Y _) fun _ => 0
    have hfr : ∀ p ∈ cubeFrontier (Fin 3), e p ∈ cubeFrontier (Fin 3) := fun p hp => by
      obtain ⟨π, hπ⟩ := mem_iUnion.1 hp
      exact mem_iUnion.2 ⟨π, (he.facetPair π).map_mem π ⟨hπ, hπ⟩⟩
    have := DefectBordism.isNormal_of_push (ψ := fun x => (χ.toHomeomorph x).1)
      hV' hkeep hbox (hUs.comp he) (fun x => (hU _).symm) h0 (by linarith)
      (fun q hq i => ⟨hq.1 i, hq.2 i⟩)
      (fun q hq _ => ⟨fun i => (hq i).1, fun i => (hq i).2⟩) hreg.isBent
      (isSphereDiagram_of_eqOn glyph hglyph hflat hbd) (fun p hp => ?_)
      (fun x => mem_cubeBoundary_iff_mem_cubeFrontier.1 (χ.toHomeomorph x).2)
      fun x => (hempty x).elim
    · rwa [show (fun _ => 0 : (DefectObj.empty D).complex.Space → Fin 3 → ℝ) = fun x => T 0 from
        funext fun x => (hempty x).elim]
    · have hpb := mem_cubeBoundary_iff_mem_cubeFrontier.2 hp
      have hmem : (fun i => (![2, 2, 1] : Fin 3 → ℝ) i * e p i) ∈ boxWithHoles ![2, 2, 1] [] := by
        refine ⟨fun i => ?_, fun o ho => by simp at ho⟩
        have := (mem_cubeBoundary_iff_mem_cubeFrontier.2 (hfr p hp)).1 i
        exact ⟨mul_nonneg (hsize i).le this.1, mul_le_of_le_one_right (hsize i).le this.2⟩
      rw [hU, show (![2, 2, 1] : Fin 3 → ℝ) * e p = fun i => (![2, 2, 1] : Fin 3 → ℝ) i * e p i
        from rfl, hkeep.stratum_eq _ hmem, hstr p hpb, hbd hpb]
  exact (ht _ _ _ _ _ (normal hW) hbd).pictured.unique (normal hW').pictured

end FurtherTheory.BallTransfer

end
