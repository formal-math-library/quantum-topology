/-
The isomorphisms between slightly moved diagrams as maps of isotopies.
-/
import Canon.FoamCategories.Lasagna.MovieMap
import Canon.Lemmas.FloerLinks.Moved.Moves
import Canon.Lemmas.FloerLinks.Moved.Traces
import Canon.Lemmas.FloerLinks.TraceUnique
import Canon.Lemmas.FoamCategories.Lasagna.MarkedPoints

/-!
# The maps between moved diagrams

The isomorphisms of the foam complexes of the images of a diagram under two oriented affine maps
are chain maps that commute with the carried maps.  If the two maps differ little on the ends from
a third, the isomorphism is the map of an isotopy of the plane that is the affine map from the one
image to the other on the marked points.

* `FloerLinks.OrientedAffine.between`: the affine map from one image to another.
* `FloerLinks.OrientedAffine.stepMap`: the chain map between two images.
* `FloerLinks.OrientedAffine.exists_isTracingMap_stepMap`: it is the map of an isotopy.
* `FloerLinks.OrientedAffine.isTracingMap_movedMap`: so is the map to the image of an
  affine map that moves nothing.
-/

noncomputable section

open Set AffineMap GlFoam FoamCat

namespace FloerLinks.OrientedAffine

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable (A B : OrientedAffine) (N : ℕ) (D : DrawnDiagram)

/-- The affine map that takes the images under `B` to those under `A`. -/
def between : OrientedAffine where
  map := B.map.symm.trans A.map
  scale := A.scale * B.symm.scale
  scale_pos := mul_pos A.scale_pos B.symm.scale_pos
  det2_linear u v := by
    show det2 (A.map.linear (B.symm.map.linear u)) (A.map.linear (B.symm.map.linear v)) = _
    rw [A.det2_linear, B.symm.det2_linear, mul_assoc]

/-- It takes the image under `B` of a point to that under `A`. -/
theorem between_apply (x : ℝ × ℝ) : (A.between B).map (B.map x) = A.map x :=
  congrArg A.map (B.map.symm_apply_apply x)

/-- The resolutions of two images correspond. -/
theorem isRenaming_between (r : D.State) :
    PlaneWeb.IsRenaming (A.between B).perm ((B.diagram D).resolution (B.stateEquiv D r))
      ((A.diagram D).resolution (A.stateEquiv D r)) := by
  have hA := A.isRenaming_resolution D r
  have hB := B.isRenaming_resolution D r
  have e : ∀ x, (A.between B).perm (B.perm x) = A.perm x := A.between_apply B
  refine ⟨fun e' => ?_, fun e' => ?_, fun e' => (A.between B).map_half _ _,
    fun p a b c _ _ _ => ?_⟩
  · obtain ⟨i, ht, hh, hth⟩ := hB.exists_preimage e'
    obtain ⟨j, ht', hh', hth'⟩ := hA.exists_image i
    exact ⟨j, by rw [ht, e, ht'], by rw [hh, e, hh'], hth'.trans hth.symm⟩
  · obtain ⟨i, ht, hh, hth⟩ := hA.exists_preimage e'
    obtain ⟨j, ht', hh', hth'⟩ := hB.exists_image i
    exact ⟨j, by rw [ht', e, ht], by rw [hh', e, hh], hth.trans hth'.symm⟩
  · show TurnsLeft _ _ _ ↔ TurnsLeft ((A.between B).map _ - (A.between B).map _)
      ((A.between B).map _ - (A.between B).map _) ((A.between B).map _ - (A.between B).map _)
    simp only [TurnsLeft, (A.between B).det2_map_diff,
      mul_pos_iff_of_pos_left (A.between B).scale_pos]

/-- The isomorphism from the one image to the other as a chain map. -/
def stepMap : GradedChainMap N (B.diagram D) (A.diagram D) 0 where
  toFun i := ((B.chainEquiv N D i).symm ≪≫ₗ A.chainEquiv N D i).toLinearMap
  comm i i' := LinearMap.ext fun x => by
    show (A.diagram D).differential N ℤ i i' (A.chainEquiv N D i ((B.chainEquiv N D i).symm x)) =
      A.chainEquiv N D i' ((B.chainEquiv N D i').symm ((B.diagram D).differential N ℤ i i' x))
    rw [A.differential_chainEquiv, B.differential_chainEquiv_symm]
  shifts i j x hx := by
    rw [add_zero]
    show A.chainEquiv N D i ((B.chainEquiv N D i).symm x) ∈ _
    rw [A.chainEquiv_mem_chainPart, ← B.chainEquiv_mem_chainPart, LinearEquiv.apply_symm_apply]
    exact hx

/-- The isomorphism to the image as a chain map. -/
def movedMap : GradedChainMap N D (A.diagram D) 0 where
  toFun i := (A.chainEquiv N D i).toLinearMap
  comm i i' := LinearMap.ext fun x => A.differential_chainEquiv N D i i' x
  shifts i j x hx := by
    rw [add_zero]
    exact (A.chainEquiv_mem_chainPart N D i j x).2 hx

/-- The carried maps commute with the maps between two images. -/
theorem toFun_stepMap_comp {D' : DrawnDiagram} {d : ℤ} (f : GradedChainMap N D D' d) (i : ℤ) :
    (A.chainMap f).toFun i ∘ₗ (A.stepMap B N D).toFun i =
      (A.stepMap B N D').toFun i ∘ₗ (B.chainMap f).toFun i :=
  LinearMap.ext fun x => by simp [chainMap, stepMap]

/-- The carried map commutes with the maps to the images. -/
theorem toFun_movedMap_comp {D' : DrawnDiagram} {d : ℤ} (f : GradedChainMap N D D' d) (i : ℤ) :
    (A.chainMap f).toFun i ∘ₗ (A.movedMap N D).toFun i =
      (A.movedMap N D').toFun i ∘ₗ f.toFun i :=
  LinearMap.ext fun x => by simp [chainMap, movedMap]

/-- The component of the map to the image. -/
theorem component_movedMap (r r' : D.State) :
    (A.movedMap N D).component r (A.stateEquiv D r') =
      if h : r' = r then h ▸ (A.stateSpaceEquiv N D r).toLinearMap else 0 := by
  classical
  by_cases h : r' = r
  · subst h
    rw [dif_pos rfl, GradedChainMap.component, dif_pos (A.stateDegree_stateEquiv D r')]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single]
    refine (A.chainEquiv_apply N D _ _ ⟨r', rfl⟩).trans ?_
    rw [Pi.single_eq_same]
    rfl
  · rw [dif_neg h, GradedChainMap.component]
    split_ifs with hd
    · refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single,
        LinearMap.zero_apply]
      refine (A.chainEquiv_apply N D _ _
        ⟨r', (A.stateDegree_stateEquiv D r').symm.trans hd⟩).trans ?_
      rw [Pi.single_eq_of_ne fun e => h (congrArg Subtype.val e), map_zero]
    · rfl

/-- The component of the map between two images, after the map to the first. -/
theorem component_stepMap (r r' : D.State) :
    ((A.stepMap B N D).component (B.stateEquiv D r) (A.stateEquiv D r')).comp
        (B.stateSpaceEquiv N D r).toLinearMap =
      if h : r' = r then h ▸ (A.stateSpaceEquiv N D r).toLinearMap else 0 := by
  classical
  rw [← A.component_movedMap]
  refine LinearMap.ext fun x => ?_
  have hB : ∀ i (q : {s : D.State // D.stateDegree s = i})
      (x : StateSpace N ℤ (D.resolution q.1)),
      B.chainEquiv N D i (Pi.single (M := fun s : {s : D.State // D.stateDegree s = i} =>
          StateSpace N ℤ (D.resolution s.1)) q x) =
        Pi.single (M := fun s : {s : (B.diagram D).State // (B.diagram D).stateDegree s = i} =>
          StateSpace N ℤ ((B.diagram D).resolution s.1))
          (B.degreeEquiv D i q) (B.stateSpaceEquiv N D q.1 x) := fun i q x => funext fun s => by
    obtain ⟨p, rfl⟩ := (B.degreeEquiv D i).surjective s
    rw [chainEquiv_apply]
    by_cases h : p = q
    · subst h
      exact (congrArg (B.stateSpaceEquiv N D p.1) (Pi.single_eq_same
          (M := fun s : {s : D.State // D.stateDegree s = i} =>
          StateSpace N ℤ (D.resolution s.1)) p x)).trans
        (Pi.single_eq_same (M := fun s : {s : (B.diagram D).State //
          (B.diagram D).stateDegree s = i} => StateSpace N ℤ ((B.diagram D).resolution s.1))
          (B.degreeEquiv D i p) (B.stateSpaceEquiv N D p.1 x)).symm
    · exact ((congrArg (B.stateSpaceEquiv N D p.1) (Pi.single_eq_of_ne
          (M := fun s : {s : D.State // D.stateDegree s = i} =>
          StateSpace N ℤ (D.resolution s.1)) h x)).trans
        (map_zero (B.stateSpaceEquiv N D p.1))).trans
        (Pi.single_eq_of_ne (M := fun s : {s : (B.diagram D).State //
          (B.diagram D).stateDegree s = i} => StateSpace N ℤ ((B.diagram D).resolution s.1))
          ((B.degreeEquiv D i).injective.ne h) (B.stateSpaceEquiv N D q.1 x)).symm
  unfold GradedChainMap.component
  by_cases h : D.stateDegree r' = D.stateDegree r
  · rw [dif_pos (by rwa [A.stateDegree_stateEquiv, B.stateDegree_stateEquiv]),
      dif_pos (by rwa [A.stateDegree_stateEquiv])]
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single,
      LinearEquiv.coe_coe]
    have : ∀ (i : ℤ) (hi : (B.diagram D).stateDegree (B.stateEquiv D r) = i)
        (hr : D.stateDegree r = i) (hr' : (A.diagram D).stateDegree (A.stateEquiv D r') = i),
        (A.stepMap B N D).toFun i (Pi.single (M := fun s : {s : (B.diagram D).State //
          (B.diagram D).stateDegree s = i} => StateSpace N ℤ ((B.diagram D).resolution s.1))
          ⟨B.stateEquiv D r, hi⟩ (B.stateSpaceEquiv N D r x)) ⟨A.stateEquiv D r', hr'⟩ =
        (A.movedMap N D).toFun i (Pi.single (M := fun s : {s : D.State // D.stateDegree s = i} =>
          StateSpace N ℤ (D.resolution s.1)) ⟨r, hr⟩ x) ⟨A.stateEquiv D r', hr'⟩ :=
      fun i hi hr hr' => by
        show A.chainEquiv N D i ((B.chainEquiv N D i).symm _) _ = A.chainEquiv N D i _ _
        rw [← (B.chainEquiv N D i).symm_apply_apply (Pi.single (M := fun s : {s : D.State //
          D.stateDegree s = i} => StateSpace N ℤ (D.resolution s.1)) ⟨r, hr⟩ x), hB i ⟨r, hr⟩ x]
        rfl
    have eq : ∀ {i j : ℤ} (e : i = j) (hi : (B.diagram D).stateDegree (B.stateEquiv D r) = i)
        (hi' : (A.diagram D).stateDegree (A.stateEquiv D r') = i),
        (A.stepMap B N D).toFun i (Pi.single (M := fun s : {s : (B.diagram D).State //
          (B.diagram D).stateDegree s = i} => StateSpace N ℤ ((B.diagram D).resolution s.1))
          ⟨B.stateEquiv D r, hi⟩ (B.stateSpaceEquiv N D r x)) ⟨A.stateEquiv D r', hi'⟩ =
        (A.stepMap B N D).toFun j (Pi.single (M := fun s : {s : (B.diagram D).State //
          (B.diagram D).stateDegree s = j} => StateSpace N ℤ ((B.diagram D).resolution s.1))
          ⟨B.stateEquiv D r, hi.trans e⟩ (B.stateSpaceEquiv N D r x))
          ⟨A.stateEquiv D r', hi'.trans e⟩ := by
      rintro i j rfl hi hi'; rfl
    exact (eq (B.stateDegree_stateEquiv D r) rfl _).trans
      (this _ (B.stateDegree_stateEquiv D r) rfl _)
  · rw [dif_neg (by rwa [A.stateDegree_stateEquiv, B.stateDegree_stateEquiv]),
      dif_neg (by rwa [A.stateDegree_stateEquiv])]
    rfl

/-- The sign of keeping the numbers of the crossings. -/
theorem renumberSign_refl {D D' : DrawnDiagram} (σ : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (hσ : ∀ c, (σ c : ℕ) = c) (r : D.State) : renumberSign σ r = 1 := by
  classical
  rw [renumberSign, Finset.filter_false_of_mem fun x _ hx =>
    lt_asymm hx.1 (Fin.lt_def.2 (hσ x.2 ▸ hσ x.1 ▸ Fin.lt_def.1 hx.2))]
  simp

/-- The straight foam of a web has the identity as map. -/
theorem stateSpaceEquiv_refl (Γ : PlaneWeb) :
    ((IsSubdivision.refl Γ).stateSpaceEquiv (N := N) (k := ℤ)).toLinearMap = LinearMap.id := by
  obtain ⟨T, hT, hid⟩ := exists_traceFoam_refl Γ
  refine (Trace.foamMap_eq_of_isTraceFoam (ψ := PlaneIsotopy.refl)
    (W := (IsSubdivision.refl Γ).downFoam)
    ⟨fun _ => rfl, (foamSupport_downFoam_refl _).trans ?_⟩ hT).trans (hid N ℤ)
  ext ⟨x, z⟩
  exact ⟨fun ⟨hx, hz⟩ => ⟨hz, x, hx, rfl⟩, fun ⟨hz, _, hy, e⟩ => ⟨e ▸ hy, hz⟩⟩

variable {D}

/-- An affine map that moves nothing has its isomorphism as map of the resting isotopy. -/
theorem isTracingMap_movedMap (hD : D.IsUncoloured) (hA : ∀ x, A.map x = x) :
    IsTracingMap (D := D) (D' := A.diagram D) PlaneIsotopy.refl (Equiv.refl _)
      (A.movedMap N D) := by
  classical
  refine ⟨hD, hD, carriesDiagram_of_lineMap (D' := A.diagram D) (Equiv.refl _) (fun _ => rfl)
    (fun _ => rfl) (fun c => A.isPositive_diagram D c)
    (fun e u => by
      show lineMap (D.tail e) (D.head e) u = lineMap (A.map (D.tail e)) (A.map (D.head e)) u
      rw [hA, hA]),
    fun r => A.forall_state.2 fun r' => ⟨fun ⟨c, hc⟩ => ?_, fun h => ?_⟩⟩
  · rw [A.component_movedMap, dif_neg]
    rintro rfl
    exact hc rfl
  · obtain rfl : r' = r := funext fun c => Fin.ext (h c).symm
    obtain ⟨η, hη, hfoam⟩ := SmallMove.exists_movedFoam (D.resolution r')
    have hon : ∀ i, PlaneIsotopy.refl.toFun 1 ((D.resolution r').tail i) =
          A.map ((D.resolution r').tail i) ∧
        PlaneIsotopy.refl.toFun 1 ((D.resolution r').head i) =
          A.map ((D.resolution r').head i) ∧
        PlaneIsotopy.refl.toFun 1 ((D.resolution r').segmentMiddle i) =
          A.map ((D.resolution r').segmentMiddle i) :=
      fun i => ⟨(hA _).symm, (hA _).symm, (hA _).symm⟩
    obtain ⟨W, hW, hmap⟩ := hfoam (D.resolution r')
      ((A.diagram D).resolution (A.stateEquiv D r')) (Equiv.refl _) PlaneIsotopy.refl
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun i z s _ => by
        show AffineMap.lineMap ((D.resolution r').tail i) ((D.resolution r').head i) s =
          _ + _ • ((D.resolution r').tail i - (D.resolution r').tail i) +
            _ • ((D.resolution r').head i - (D.resolution r').head i)
        rw [sub_self, sub_self, smul_zero, smul_zero, add_zero, add_zero]
        rfl)
      (fun i v _ => by
        show ‖v - v‖ < η ∧ ‖v - v‖ < η
        rw [sub_self, norm_zero]
        exact ⟨hη, hη⟩)
      (SmallMove.isRenaming_refl _) (A.isRenaming_congr (A.isRenaming_resolution D r') hon)
    refine ⟨W, hW, ?_⟩
    have hdual := DrawnDiagram.isDualWeb_resolution D N r'
    have key := hmap N hdual hdual (DrawnDiagram.isDualWeb_resolution (A.diagram D) N _)
    rw [SmallMove.renameEquiv_refl, LinearMap.comp_id, stateSpaceEquiv_refl, LinearMap.comp_id]
      at key
    rw [A.component_movedMap, dif_pos rfl, renumberSign_refl (D' := A.diagram D) _ fun _ => rfl,
      one_smul, key.trans (A.renameEquiv_congr hdual _ (A.isRenaming_resolution D r') _ hon)]
    rfl

/-- **Small motions.**  Near every affine map the isomorphism between the images of two others is
the map of an isotopy that is the affine map between them on all resolutions. -/
theorem _root_.Supplements.exists_isTracingMap_stepMap (hD : D.IsUncoloured)
    (C : OrientedAffine) :
    ∃ η > 0, ∀ A B : OrientedAffine,
      (∀ e, ‖A.map (D.tail e) - C.map (D.tail e)‖ < η ∧
        ‖A.map (D.head e) - C.map (D.head e)‖ < η) →
      (∀ e, ‖B.map (D.tail e) - C.map (D.tail e)‖ < η ∧
        ‖B.map (D.head e) - C.map (D.head e)‖ < η) →
      ∃ ψ : PlaneIsotopy,
        IsTracingMap (D := B.diagram D) (D' := A.diagram D) ψ (Equiv.refl _) (A.stepMap B N D) ∧
          ∀ s, EqOn (ψ.toFun 1) (A.between B).map (webSupport ((B.diagram D).resolution s)) := by
  classical
  set E := C.diagram D with hE
  have hE' : E.IsUncoloured := hD
  choose ρr hρr hfoam using fun r : E.State => SmallMove.exists_movedFoam (E.resolution r)
  obtain ⟨ρ, hρ, hρle⟩ : ∃ ρ > 0, ∀ r, ρ ≤ ρr r := by
    rcases isEmpty_or_nonempty E.State with hE | hE
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨r₀, hr₀⟩ := Finite.exists_min ρr
      exact ⟨ρr r₀, hρr r₀, hr₀⟩
  obtain ⟨η, hη, hcarrier⟩ := SmallMove.exists_carrier hE' hρ
  refine ⟨η, hη, fun A B hA hB => ?_⟩
  obtain ⟨π, ψ, hlow, hhigh, h₁, h₂, hpiece⟩ := hcarrier (B.diagram D) (A.diagram D)
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
    hB (fun _ => rfl) (fun _ => rfl) hA
  have hend : ∀ x : E.Piece, π (E.pieceTail x) = (B.between C).map (E.pieceTail x) ∧
      π (E.pieceHead x) = (B.between C).map (E.pieceHead x) ∧
      ψ.toFun 1 (π (E.pieceTail x)) = (A.between C).map (E.pieceTail x) ∧
      ψ.toFun 1 (π (E.pieceHead x)) = (A.between C).map (E.pieceHead x) := by
    rintro (e | ⟨c, i⟩)
    · refine ⟨(h₁.tail e).trans ?_, (h₁.head e).trans ?_, (h₂.tail e).trans ?_,
        (h₂.head e).trans ?_⟩ <;> exact (between_apply _ C _).symm
    · have hn : ∀ k, π (E.node c k) = (B.between C).map (E.node c k) := fun k =>
        (h₁.node c k).trans ((B.node_diagram D c k).trans ((between_apply B C _).symm.trans
          (congrArg (B.between C).map (C.node_diagram D c k).symm)))
      have hn₂ : ∀ k, ψ.toFun 1 (π (E.node c k)) = (A.between C).map (E.node c k) := fun k =>
        (h₂.node c k).trans ((A.node_diagram D c k).trans ((between_apply A C _).symm.trans
          (congrArg (A.between C).map (C.node_diagram D c k).symm)))
      exact ⟨hn _, hn _, hn₂ _, hn₂ _⟩
  have hline : ∀ e, D.IsPlain e → ∀ u ∈ Icc (0 : ℝ) 1,
      ψ.toFun 1 (lineMap (B.map (D.tail e)) (B.map (D.head e)) u) =
        lineMap (A.map (D.tail e)) (A.map (D.head e)) u := fun e he u hu => by
    obtain ⟨-, hfan, -⟩ := hpiece (.inl e) fun e' h' => by cases h'; exact he
    obtain ⟨t₁, t₂, t₃, t₄⟩ := hend (.inl e)
    rw [t₁] at t₃
    rw [t₂] at t₄
    rw [t₁, t₂, t₃, t₄] at hfan
    have := hfan.apply_one hu
    change ψ.toFun 1 (lineMap ((B.between C).map (C.map (D.tail e)))
        ((B.between C).map (C.map (D.head e))) u) =
      lineMap ((A.between C).map (C.map (D.tail e))) ((A.between C).map (C.map (D.head e))) u
      at this
    simpa only [between_apply] using this
  refine ⟨ψ, ⟨hD, hD, SmallMove.carriesDiagram_of_plain (D' := A.diagram D)
    (SmallMove.IsCarrying.between (π := (ψ.toFun 1).toEquiv) h₁ h₂ hE' hD)
    fun e he u hu => hline e he u hu, ?_⟩, ?_⟩
  · refine B.forall_state.2 fun r => A.forall_state.2 fun r' => ⟨fun ⟨c, hc⟩ => ?_, fun h => ?_⟩
    · refine B.component_ext fun x => ?_
      have := LinearMap.congr_fun (A.component_stepMap B N D r r') x
      rw [dif_neg (fun e : r' = r => hc (by subst e; rfl))] at this
      exact this
    · obtain rfl : r' = r := funext fun c => Fin.ext (h c).symm
      set R := C.stateEquiv D r' with hR
      have hseg : ∀ i, ∀ e, E.pieceAt R i = .inl e → E.IsPlain e := fun i e he =>
        E.isPlain_of_present R (he ▸ E.pieceThickness_pieceAt R i)
      have hhalf : ∀ p q : ℝ × ℝ, lineMap p q (1 / 2 : ℝ) = (1 / 2 : ℝ) • (p + q) :=
        fun p q => by simp only [lineMap_apply_module]; module
      have hI : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
      have hon₀ : ∀ i, π ((E.resolution R).tail i) = (B.between C).map ((E.resolution R).tail i) ∧
          π ((E.resolution R).head i) = (B.between C).map ((E.resolution R).head i) ∧
          π ((E.resolution R).segmentMiddle i) =
            (B.between C).map ((E.resolution R).segmentMiddle i) := fun i => by
        obtain ⟨t₁, t₂, -, -⟩ := hend (E.pieceAt R i)
        refine ⟨t₁, t₂, ?_⟩
        have := (hpiece _ (hseg i)).1 (1 / 2) hI
        rw [hhalf, hhalf, t₁, t₂, ← (B.between C).map_half] at this
        exact this
      have hon₁ : ∀ i, π.toEquiv.trans (ψ.toFun 1).toEquiv ((E.resolution R).tail i) =
            (A.between C).map ((E.resolution R).tail i) ∧
          π.toEquiv.trans (ψ.toFun 1).toEquiv ((E.resolution R).head i) =
            (A.between C).map ((E.resolution R).head i) ∧
          π.toEquiv.trans (ψ.toFun 1).toEquiv ((E.resolution R).segmentMiddle i) =
            (A.between C).map ((E.resolution R).segmentMiddle i) := fun i => by
        obtain ⟨-, -, t₃, t₄⟩ := hend (E.pieceAt R i)
        refine ⟨t₃, t₄, ?_⟩
        show ψ.toFun 1 (π ((1 / 2 : ℝ) • (E.pieceTail _ + E.pieceHead _))) =
          (A.between C).map ((1 / 2 : ℝ) • (E.pieceTail _ + E.pieceHead _))
        have hm := (hpiece _ (hseg i)).1 (1 / 2) hI
        rw [hhalf] at hm
        rw [hm, (hpiece _ (hseg i)).2.1.apply_one hI, t₃, t₄, hhalf, (A.between C).map_half]
      obtain ⟨W, hW, hmap⟩ := hfoam R ((B.diagram D).resolution (B.stateEquiv D r'))
        ((A.diagram D).resolution (A.stateEquiv D r')) π.toEquiv ψ hlow hhigh
        (fun i => (hpiece _ (hseg i)).1) (fun i => (hpiece _ (hseg i)).2.1)
        (fun i v hv => ⟨((hpiece _ (hseg i)).2.2 v hv).1.trans_le (hρle R),
          ((hpiece _ (hseg i)).2.2 v hv).2.trans_le (hρle R)⟩)
        ((B.between C).isRenaming_congr (B.isRenaming_between C D r') hon₀)
        ((A.between C).isRenaming_congr (A.isRenaming_between C D r') hon₁)
      refine ⟨W, hW, B.component_ext fun x => ?_⟩
      have hdC := DrawnDiagram.isDualWeb_resolution E N R
      have hdB := DrawnDiagram.isDualWeb_resolution (B.diagram D) N (B.stateEquiv D r')
      have hdA := DrawnDiagram.isDualWeb_resolution (A.diagram D) N (A.stateEquiv D r')
      have key := hmap N hdC hdB hdA
      rw [stateSpaceEquiv_refl, LinearMap.comp_id,
        (B.between C).renameEquiv_congr hdC hdB (B.isRenaming_between C D r') _ hon₀,
        (A.between C).renameEquiv_congr hdC hdA (A.isRenaming_between C D r') _ hon₁] at key
      have cB := SmallMove.renameEquiv_comp (DrawnDiagram.isDualWeb_resolution D N r') hdC hdB
        (C.isRenaming_resolution D r') (B.isRenaming_between C D r') (B.isRenaming_resolution D r')
        fun y => (B.between_apply C y).symm
      have cA := SmallMove.renameEquiv_comp (DrawnDiagram.isDualWeb_resolution D N r') hdC hdA
        (C.isRenaming_resolution D r') (A.isRenaming_between C D r') (A.isRenaming_resolution D r')
        fun y => (A.between_apply C y).symm
      have hstep := LinearMap.congr_fun (A.component_stepMap B N D r' r') x
      rw [dif_pos rfl] at hstep
      rw [renumberSign_refl (D' := A.diagram D) _ (fun _ => rfl), one_smul]
      refine hstep.trans ?_
      have := LinearMap.congr_fun key (C.stateSpaceEquiv N D r' x)
      rw [LinearMap.comp_apply] at this
      rw [show B.stateSpaceEquiv N D r' x = _ from (LinearMap.congr_fun cB x).symm,
        show (A.stateSpaceEquiv N D r').toLinearMap x = _ from (LinearMap.congr_fun cA x).symm]
      exact this.symm
  · refine B.forall_state.2 fun r x hx => ?_
    obtain ⟨e, he⟩ := mem_iUnion.1 hx
    obtain ⟨i, ht, hh, -⟩ := (B.isRenaming_between C D r).exists_preimage e
    rw [ht, hh, segment_eq_image_lineMap] at he
    obtain ⟨u, hu, rfl⟩ := he
    have hcomp : ∀ x, (A.between B).map ((B.between C).map x) = (A.between C).map x := fun x => by
      obtain ⟨y, rfl⟩ := C.map.surjective x
      rw [between_apply, between_apply, between_apply]
    have hfan := (hpiece (E.pieceAt (C.stateEquiv D r) i) fun e he =>
      E.isPlain_of_present _ (he ▸ E.pieceThickness_pieceAt (C.stateEquiv D r) i)).2.1
    obtain ⟨t₁, t₂, t₃, t₄⟩ := hend (E.pieceAt (C.stateEquiv D r) i)
    have key := hfan.apply_one hu
    rw [t₃, t₄, t₁, t₂, ← hcomp, ← hcomp] at key
    exact key.trans ((A.between B).map.toAffineMap.apply_lineMap _ _ u).symm

/-- So it is the affine map between them on the marked points. -/
theorem exists_isTracingMap_stepMap (hD : D.IsUncoloured) (C : OrientedAffine) :
    ∃ η > 0, ∀ A B : OrientedAffine,
      (∀ e, ‖A.map (D.tail e) - C.map (D.tail e)‖ < η ∧
        ‖A.map (D.head e) - C.map (D.head e)‖ < η) →
      (∀ e, ‖B.map (D.tail e) - C.map (D.tail e)‖ < η ∧
        ‖B.map (D.head e) - C.map (D.head e)‖ < η) →
      ∃ ψ : PlaneIsotopy,
        IsTracingMap (D := B.diagram D) (D' := A.diagram D) ψ (Equiv.refl _) (A.stepMap B N D) ∧
          EqOn (ψ.toFun 1) (A.between B).map (markedSupport (B.diagram D)) := by
  obtain ⟨η, hη, h⟩ := Supplements.exists_isTracingMap_stepMap N hD C
  refine ⟨η, hη, fun A B hA hB => ?_⟩
  obtain ⟨ψ, hψ, he⟩ := h A B hA hB
  exact ⟨ψ, hψ, (he 0).mono
    (Supplements.markedSupport_subset_webSupport (D := B.diagram D) hD 0)⟩

end FloerLinks.OrientedAffine

end
