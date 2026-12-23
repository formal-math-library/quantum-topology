/-
Bundles, forms and markings over bifolds carried along homeomorphisms.
-/
import Canon.InstantonFloer.Webs.BifoldConnection
import Canon.Lemmas.StatementNotions.ConicalBifold.Move
import Canon.Lemmas.TopManifold.FullDimensionClopen

/-!
# Bundles over moved bifolds

A bifold carried along a homeomorphism has the same bundles, the same forms and the same lifts and
markings as before.

## Main definitions

* `FurtherProofs.FoamMaps.moveBundle`: the bundles over a moved bifold.
* `FurtherProofs.FoamMaps.moveSpin`: their lifts.

## Main results

* `FurtherProofs.FoamMaps.isCompatible_move_iff`
* `FurtherProofs.FoamMaps.isMarking_move_iff`
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb StatementNotions.ConicalBifold

noncomputable section

namespace FurtherProofs.FoamMaps

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S S' R R' T T' U U' w w' : Set M} {A : BifoldAtlas n I M S} {Θ : M ≃ₜ M}
  {hS : ∀ p, Θ p ∈ S' ↔ p ∈ S}
  {hs : ∀ i, ∀ x ∈ A.domain i, IsFree (A.axes i) x →
    ContMDiffAt 𝓘(ℝ, Coord n) I ∞ (Θ ∘ A.chart i) x ∧
      Function.Bijective (mfderiv 𝓘(ℝ, Coord n) I (Θ ∘ A.chart i) x)}

/-- The changes of charts of a moved bifold. -/
theorem isLift_move {i j : A.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (h : A.IsLift i j U ψ) : (move A Θ hS hs).IsLift i j U ψ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun r hr => congrArg Θ (h.2.2.2.2 r hr)⟩

/-- The bundles over a moved bifold. -/
def moveBundle : BifoldBundle A ≃ BifoldBundle (move A Θ hS hs) where
  toFun P :=
    { transition := P.transition
      isRotation := fun i j x y hx hy h => P.isRotation i j x y hx hy (Θ.injective h)
      transition_self := P.transition_self
      transition_comp := fun i j l x y z hx hy hz h h' =>
        P.transition_comp i j l x y z hx hy hz (Θ.injective h) (Θ.injective h')
      exists_extension := fun i j U ψ h => P.exists_extension i j U ψ (isLift_of_move h)
      nontrivial_action := P.nontrivial_action }
  invFun P :=
    { transition := P.transition
      isRotation := fun i j x y hx hy h => P.isRotation i j x y hx hy (congrArg Θ h)
      transition_self := P.transition_self
      transition_comp := fun i j l x y z hx hy hz h h' =>
        P.transition_comp i j l x y z hx hy hz (congrArg Θ h) (congrArg Θ h')
      exists_extension := fun i j U ψ h => P.exists_extension i j U ψ (isLift_move h)
      nontrivial_action := P.nontrivial_action }
  left_inv _ := rfl
  right_inv _ := rfl

/-- A property of the changes of charts of a moved bifold. -/
theorem forall_isLift_move_iff
    {p : A.Index → A.Index → Set (Coord n) → (Coord n → Coord n) → Prop} :
    (∀ i j U ψ, (move A Θ hS hs).IsLift i j U ψ → p i j U ψ) ↔
      ∀ i j U ψ, A.IsLift i j U ψ → p i j U ψ :=
  ⟨fun h i j U ψ hψ => h i j U ψ (isLift_move hψ),
    fun h i j U ψ hψ => h i j U ψ (isLift_of_move hψ)⟩

/-- The isomorphisms of bundles over a moved bifold. -/
theorem isBundleIso_move_iff {P Q : BifoldBundle A} {τ : FrameZeroForm A} :
    (moveBundle (hS := hS) (hs := hs) P).IsBundleIso (moveBundle Q) τ ↔ P.IsBundleIso Q τ :=
  and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h i j x y hx hy e => h i j x y hx hy (congrArg Θ e),
      fun h i j x y hx hy e => h i j x y hx hy (Θ.injective e)⟩)

/-- The connections over a moved bifold. -/
theorem isConnection_move_iff {P : BifoldBundle A} {B : FrameOneForm A} :
    (moveBundle (hS := hS) (hs := hs) P).IsConnection B ↔ P.IsConnection B :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl forall_isLift_move_iff))

/-- The sections over a moved bifold. -/
theorem isZeroForm_move_iff {P : BifoldBundle A} {u : FrameZeroForm A} :
    (moveBundle (hS := hS) (hs := hs) P).IsZeroForm u ↔ P.IsZeroForm u :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl forall_isLift_move_iff))

/-- The 1-forms over a moved bifold. -/
theorem isOneForm_move_iff {P : BifoldBundle A} {u : FrameOneForm A} :
    (moveBundle (hS := hS) (hs := hs) P).IsOneForm u ↔ P.IsOneForm u :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl forall_isLift_move_iff))

/-- The 2-forms over a moved bifold. -/
theorem isTwoForm_move_iff {P : BifoldBundle A} {u : FrameTwoForm A} :
    (moveBundle (hS := hS) (hs := hs) P).IsTwoForm u ↔ P.IsTwoForm u :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    forall_isLift_move_iff)))

/-- The lifts of a bundle over a moved bifold. -/
def moveSpin (P : BifoldBundle A) (hR : ∀ p, Θ p ∈ R' ↔ p ∈ R) :
    SpinLift P R ≃ SpinLift (moveBundle (hS := hS) (hs := hs) P) R' where
  toFun L :=
    { pieces := L.pieces
      isOpen_piece := fun p hp => ⟨(L.isOpen_piece p hp).1, fun x hx =>
        ⟨((L.isOpen_piece p hp).2 x hx).1, (hR _).2 ((L.isOpen_piece p hp).2 x hx).2⟩⟩
      exists_piece := fun m hm => by
        obtain ⟨p, hp, x, hx, e⟩ := L.exists_piece (Θ.symm m)
          ((hR _).1 (by rwa [Θ.apply_symm_apply]))
        exact ⟨p, hp, x, hx, (congrArg Θ e).trans (Θ.apply_symm_apply m)⟩
      lift := L.lift
      liftsRotation := fun p hp q hq x hx y hy h =>
        L.liftsRotation p hp q hq x hx y hy (Θ.injective h)
      lift_comp := fun p hp q hq o ho x hx y hy z hz h h' =>
        L.lift_comp p hp q hq o ho x hx y hy z hz (Θ.injective h) (Θ.injective h')
      continuousOn_lift := fun p hp q hq U ψ h =>
        L.continuousOn_lift p hp q hq U ψ (isLift_of_move h) }
  invFun L :=
    { pieces := L.pieces
      isOpen_piece := fun p hp => ⟨(L.isOpen_piece p hp).1, fun x hx =>
        ⟨((L.isOpen_piece p hp).2 x hx).1, (hR _).1 ((L.isOpen_piece p hp).2 x hx).2⟩⟩
      exists_piece := fun m hm => by
        obtain ⟨p, hp, x, hx, e⟩ := L.exists_piece (Θ m) ((hR m).2 hm)
        exact ⟨p, hp, x, hx, Θ.injective e⟩
      lift := L.lift
      liftsRotation := fun p hp q hq x hx y hy h =>
        L.liftsRotation p hp q hq x hx y hy (congrArg Θ h)
      lift_comp := fun p hp q hq o ho x hx y hy z hz h h' =>
        L.lift_comp p hp q hq o ho x hx y hy z hz (congrArg Θ h) (congrArg Θ h')
      continuousOn_lift := fun p hp q hq U ψ h =>
        L.continuousOn_lift p hp q hq U ψ (isLift_move h) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Isomorphisms which extend to the lifts** over a moved bifold. -/
theorem isCompatible_move_iff {P Q : BifoldBundle A} {Z Z' : Set M}
    {hR : ∀ p, Θ p ∈ R' ↔ p ∈ R} {hZ : ∀ p, Θ p ∈ Z' ↔ p ∈ Z} {L : SpinLift P R}
    {L' : SpinLift Q Z} {τ : FrameZeroForm A} (hT : ∀ p, Θ p ∈ T' ↔ p ∈ T) :
    (moveSpin (hS := hS) (hs := hs) P hR L).IsCompatible
        (moveSpin (hS := hS) (hs := hs) Q hZ L') T' τ ↔ L.IsCompatible L' T τ := by
  refine exists_congr fun u => and_congr ⟨?_, ?_⟩ (and_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)
  · exact fun h p hp q hq x hx y hy e hm =>
      h p hp q hq x hx y hy (congrArg Θ e) ((hT _).2 hm)
  · exact fun h p hp q hq x hx y hy e hm =>
      h p hp q hq x hx y hy (Θ.injective e) ((hT _).1 hm)
  · exact fun h p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hm =>
      h p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' (congrArg Θ e) (congrArg Θ e')
        (congrArg Θ e'') ((hT _).2 hm)
  · exact fun h p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hm =>
      h p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' (Θ.injective e) (Θ.injective e')
        (Θ.injective e'') ((hT _).1 hm)
  · exact fun h p hp q hq U ψ hψ => (h p hp q hq U ψ (isLift_move hψ)).mono
      fun r hr => ⟨hr.1, hr.2.1, (hT _).2 hr.2.2⟩
  · exact fun h p hp q hq U ψ hψ => (h p hp q hq U ψ (isLift_of_move hψ)).mono
      fun r hr => ⟨hr.1, hr.2.1, (hT _).1 hr.2.2⟩

/-- The marked part off the singular set and the curve. -/
theorem mem_move_iff (hS : ∀ p, Θ p ∈ S' ↔ p ∈ S) (hU : ∀ p, Θ p ∈ U' ↔ p ∈ U)
    (hw : ∀ p ∈ U, (Θ p ∈ w' ↔ p ∈ w)) (p : M) : Θ p ∈ U' \ (S' ∪ w') ↔ p ∈ U \ (S ∪ w) :=
  (and_congr_left' (hU p)).trans
    (and_congr_right fun h => not_congr (or_congr (hS p) (hw p h)))

/-- Submanifolds of codimension two are moved along. -/
theorem isCodimTwoAt_move_iff {V V' : Set M} (hV : ∀ p, Θ p ∈ V' ↔ p ∈ V)
    (hw : ∀ p ∈ V, (Θ p ∈ w' ↔ p ∈ w)) (m : M) :
    IsCodimTwoAt n V' w' (Θ m) ↔ IsCodimTwoAt n V w m := by
  have h1 : V' ∈ 𝓝 (Θ m) ↔ V ∈ 𝓝 m := by
    rw [← Θ.map_nhds_eq, Filter.mem_map, show Θ ⁻¹' V' = V from Set.ext hV]
  have h2 : w ∩ interior V = Θ ⁻¹' w' ∩ interior V :=
    Set.ext fun p => and_congr_left fun hp => (hw p (interior_subset hp)).symm
  refine (and_congr_left' h1).trans (and_congr_right fun hm => exists_congr fun k =>
    and_congr_right' ⟨fun h => ?_, fun h => .of_isOpenEmbedding Θ.isOpenEmbedding
      (h.of_inter_eq isOpen_interior (mem_interior_iff_mem_nhds.2 hm) h2)⟩)
  have h3 := h.image_homeomorph Θ.symm
  rw [Θ.symm_apply_apply, Θ.image_symm] at h3
  exact h3.of_inter_eq isOpen_interior (mem_interior_iff_mem_nhds.2 hm) h2.symm

/-- **The markings over a moved bifold.** -/
theorem isMarking_move_iff {P : BifoldBundle A} {hR : ∀ p, Θ p ∈ R' ↔ p ∈ R}
    {L : SpinLift P R} (hU : ∀ p, Θ p ∈ U' ↔ p ∈ U) (hw : ∀ p ∈ U, (Θ p ∈ w' ↔ p ∈ w)) :
    (moveSpin (hS := hS) (hs := hs) P hR L).IsMarking U' w' ↔ L.IsMarking U w := by
  have hc := isCodimTwoAt_move_iff (n := n) (V := U \ S) (V' := U' \ S')
    (fun p => and_congr (hU p) (not_congr (hS p))) fun p hp => hw p hp.1
  refine and_congr ?_ ⟨fun h m hm => ?_, fun h m hm => ?_⟩
  · rw [Set.ext_iff, Set.ext_iff, Θ.surjective.forall]
    exact forall_congr' fun p => iff_congr (hR p) (mem_move_iff hS hU hw p)
  · obtain ⟨h0, h⟩ := h (Θ m) ⟨⟨(hw m hm.1.2).2 hm.1.1, (hU m).2 hm.1.2⟩,
      fun h2 => hm.2 ((hS m).1 h2)⟩
    refine ⟨(hc m).1 h0, fun N hN hmN hNU L' hL => ?_⟩
    have h1 (p) : Θ p ∈ Θ.symm ⁻¹' N ↔ p ∈ N := by simp
    refine h _ (hN.preimage Θ.symm.continuous) ((h1 m).2 hmN) ?_ (moveSpin P h1 L')
      ((isCompatible_move_iff (T := N \ w) (T' := (Θ.symm ⁻¹' N) \ w')
        fun p => (and_congr_left' (h1 p)).trans
          (and_congr_right fun hp => not_congr (hw p (hNU hp).1))).2 hL)
    intro p hp
    have h2 := hNU hp
    rw [← Θ.apply_symm_apply p]
    exact ⟨(hU _).2 h2.1, fun h3 => h2.2 ((hS _).1 h3)⟩
  · obtain ⟨m, rfl⟩ := Θ.surjective m
    have h1 := (hU m).1 hm.1.2
    obtain ⟨h0, h⟩ := h m ⟨⟨(hw m h1).1 hm.1.1, h1⟩, fun h2 => hm.2 ((hS m).2 h2)⟩
    exact ⟨(hc m).2 h0, fun N hN hmN hNU L' hL => h _ (hN.preimage Θ.continuous) hmN
      (fun p hp => ⟨(hU p).1 (hNU hp).1, fun h3 => (hNU hp).2 ((hS p).2 h3)⟩)
      ((moveSpin P fun _ => Iff.rfl).symm L')
      ((isCompatible_move_iff (hZ := fun _ => Iff.rfl) (T := (Θ ⁻¹' N) \ w) (T' := N \ w')
        fun p => and_congr_right fun hp => not_congr (hw p ((hU p).1 (hNU hp).1))).1 hL)⟩

end FurtherProofs.FoamMaps
