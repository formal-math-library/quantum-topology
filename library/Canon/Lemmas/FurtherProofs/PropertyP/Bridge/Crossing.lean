/-
Two necks of a connected space are cut and joined crosswise.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ExchangeSpace
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Outlets
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CarriedField
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SumPiece

/-!
# Crossing necks

A connected twisted space is cut at the middles of two necks.  The inner half of the first neck and
the outer half of the second one are joined.  The other two halves are joined, too, if the result is
connected then, and else the part of the space with these halves is left out.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsCrossing.isConnected`: the new space is connected.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

theorem TwistedSpace.isField (X : TwistedSpace) : Piece.IsField (X := X.toPiece) X.complexField :=
  have h : IsComplexField X.toPiece.isLocalFrameOn (Fin 2 → ℤˣ) X.complexField := X.isComplexField
  ⟨h.contMDiff, h.mul_self, h.smul⟩

namespace SurfaceNeck

variable {K : SurfaceNeck} {X : TwistedSpace} {k k' : K.piece → X.toPiece}
  {O : Fin 3 → Set X.toPiece}

/-- A neck lies on one side. -/
theorem forall_mem_or {P : Piece (Fin 2 → ℤˣ) pairTwist} {c : K.piece → P} (hc : Piece.IsPart c)
    {D : Set P} (hD : IsClopen D) (hDG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ D, g • x ∈ D) :
    (∀ x, c x ∈ D) ∨ ∀ x, c x ∉ D := by
  by_cases h : ∃ x, c x ∈ D
  · obtain ⟨x, hx⟩ := h
    exact .inl fun y => forall_mem ordConnected_univ isOpen_univ hc hD.isOpen hD.compl.isOpen
      disjoint_compl_right hDG (fun x _ => em _) ⟨x, trivial, hx⟩ trivial
  · exact .inr (not_exists.1 h)

/-- **The new space is connected**, if the sides without the first new neck do not contain the other
two halves of the old necks. -/
theorem IsCrossing.isConnected (h : K.IsCrossing k k' O) (hX : X.IsConnected) {ν : Type}
    {a b : ν → K.piece → X.toPiece} {V : Opens X.toPiece}
    (hV : Piece.IsSide (K.between k k') (V : Set X.toPiece)) (hab : K.IsCut a b V)
    {Y : TwistedSpace} {c : ν → K.piece → Y.toPiece}
    {ι : X.toPiece.restrict V hV.smul_mem → Y.toPiece} (hι : K.IsExchange a b c ι) {i : ν}
    (hi : a i = k) (hD : ∀ D : Set Y.toPiece, IsClopen D →
      (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ D, g • x ∈ D) → (∀ x, c i x ∉ D) → ∀ x : V, ι x ∈ D →
        x.1 ∉ O 1 ∧ x.1 ∉ O 2) : Y.IsConnected := by
  subst hi
  obtain ⟨z, hz⟩ := K.exists_inner
  have key : ∀ D : Set Y.toPiece, IsClopen D → (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ D, g • x ∈ D) →
      (∀ x, c i x ∉ D) → D = ∅ := by
    intro D hDc hDG hi
    have h1 := hV.image (hDc.preimage hι.isPart.contMDiff.continuous) fun g x hx => by
      rw [mem_preimage, hι.isPart.map_smul]
      exact hDG g _ hx
    have h2 : ∀ x : V, ι x ∉ D := fun x hx => by
      refine (h.eq_empty hX h1 (Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)).subset
        ⟨x, hx, rfl⟩
      · refine disjoint_left.2 fun y hy hyO => ?_
        obtain ⟨v, hv, hvz⟩ := (h.isOutlet 0).subset_of_mem h1 hyO hy (h.left_inner hz)
        refine hi z (hι.apply_left i z (hab.left_mem i hz) hz ▸ ?_)
        exact (congrArg (ι · ∈ D) (Subtype.ext hvz)).mp hv
      · rw [disjoint_left]
        rintro _ ⟨v, hv, rfl⟩
        exact (hD D hDc hDG hi v hv).1
      · rw [disjoint_left]
        rintro _ ⟨v, hv, rfl⟩
        exact (hD D hDc hDG hi v hv).2
    refine eq_empty_of_forall_notMem fun y hy => ?_
    rcases hι.mem_or y with ⟨x, rfl⟩ | ⟨j, x, hx, rfl⟩
    · exact h2 x hy
    · obtain ⟨v, hv, hv1⟩ := (exists_near_middle hx ((hDc.isOpen.preimage
        (hι.isIn j).isPart.contMDiff.continuous).mem_nhds hy)).1
      exact h2 _ ((congrArg (· ∈ D) (hι.apply_left j v (hab.left_mem j hv1) hv1)).mpr hv)
  constructor
  · obtain ⟨r, hr⟩ := hι.exists_time
    obtain ⟨x, hx, hxr⟩ := (h.isOutlet 0).exists_late (r + 2)
    have h1 := (hr ⟨x, (h.isOutlet 0).subset_of_mem hV (h.left_inner hz) (hab.left_mem i hz) hx⟩).1
    obtain ⟨j, -⟩ := Y.isEndSystem.exists_eq _ (h1 ▸ lateTime_pos_iff.2 (by linarith))
    exact j.pos
  · intro D hDc hDG hne
    rcases forall_mem_or (hι.isIn i).isPart hDc hDG with h1 | h1
    · refine compl_empty_iff.1 (key Dᶜ hDc.compl (fun g x hx hx' => hx ?_) fun x hx => hx (h1 x))
      exact (congrArg (· ∈ D) (inv_smul_smul g x)).mp (hDG g⁻¹ _ hx')
    · exact absurd (key D hDc hDG h1) hne.ne_empty

/-- If both pairs of halves are joined, no side of the new space lies off the first new neck. -/
private theorem IsCrossing.notMem_of_two (h : K.IsCrossing k k' O) {V : Opens X.toPiece}
    (hV : Piece.IsSide (K.between k k') (V : Set X.toPiece)) (hab : K.IsCut ![k, k'] ![k', k] V)
    {Y : TwistedSpace} {c : Fin 2 → K.piece → Y.toPiece}
    {ι : X.toPiece.restrict V hV.smul_mem → Y.toPiece} (hι : K.IsExchange ![k, k'] ![k', k] c ι)
    (hS : ¬∃ S : Set X.toPiece, Piece.IsSide (K.between k k') S ∧ O 0 ⊆ S ∧ Disjoint S (O 1) ∧
      Disjoint S (O 2)) {D : Set Y.toPiece} (hD : IsClopen D)
    (hDG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ D, g • x ∈ D) (h0 : ∀ x, c 0 x ∉ D) {x : V} (hx : ι x ∈ D) :
    x.1 ∉ O 1 ∧ x.1 ∉ O 2 := by
  obtain ⟨z, hz⟩ := K.exists_inner
  obtain ⟨z', hz'⟩ := K.exists_outer
  have h2 := hV.image (hD.preimage hι.isPart.contMDiff.continuous) fun g x hx => by
    rw [mem_preimage, hι.isPart.map_smul]
    exact hDG g _ hx
  have h3 : ∀ {y} (hy : y ∈ V) {w}, ι ⟨y, hy⟩ = w →
      (y ∈ (Subtype.val : V → X.toPiece) '' (ι ⁻¹' D) ↔ w ∈ D) := fun {y} hy w hw =>
    ⟨fun ⟨u, hu, huy⟩ => hw ▸ (congrArg (ι · ∈ D) (Subtype.ext huy)).mp hu,
      fun h => ⟨⟨y, hy⟩, (congrArg (· ∈ D) hw).mpr h, rfl⟩⟩
  have h4 := h3 _ (hι.apply_left 0 z (hab.left_mem 0 hz) hz)
  have h5 := h3 _ (hι.apply_left 1 z (hab.left_mem 1 hz) hz)
  have h6 := h3 _ (hι.apply_right 1 z' (hab.right_mem 1 hz') hz')
  have hO := fun i y => (h.isOutlet i).subset_of_mem (x := y) h2
  rcases forall_mem_or (hι.isIn 1).isPart hD hDG with h7 | h7
  · refine absurd ⟨_, h2.diff h.smul_mem_between, fun y hy => ⟨(h.isOutlet 0).subset hy, fun hyE =>
      h0 z (h4.1 (hO 0 y hy hyE (h.left_inner hz)))⟩, disjoint_left.2 fun y hy hyO => hy.2 ?_,
        disjoint_left.2 fun y hy hyO => hy.2 ?_⟩ hS
    · exact hO 1 _ (h.left_outer hz') (h6.2 (h7 z')) hyO
    · exact hO 2 _ (h.right_inner hz) (h5.2 (h7 z)) hyO
  · exact ⟨fun hxO => h7 z' (h6.1 (hO 1 _ hxO ⟨x, hx, rfl⟩ (h.left_outer hz'))),
      fun hxO => h7 z (h5.1 (hO 2 _ hxO ⟨x, hx, rfl⟩ (h.right_inner hz)))⟩

/-- A side is closed up to the middles of the necks. -/
theorem mem_or_of_mem_closure {V : Set X.toPiece} (hV : Piece.IsSide (K.between k k') V)
    {y : X.toPiece} (hy : y ∈ closure V) : y ∈ V ∨ ∃ x, ‖K.plane x‖ = 1 ∧ (k x = y ∨ k' x = y) := by
  by_cases h1 : y ∈ K.between k k'
  · refine .inl (by_contra fun h2 => ?_)
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hy _ hV.isOpen_diff ⟨h1, h2⟩
    exact hz.2 hz'
  · simp only [between, mem_ofPred, not_forall, not_and_or, not_not, exists_prop] at h1
    exact .inr h1

/-- The inner half of a neck and the outer half of another one. -/
theorem exists_halves (hk : K.IsIn X k) (hk' : K.IsIn X k') (h : Disjoint (range k) (range k'))
    {U : Opens K.piece} (hU : ∀ x, x ∈ U ↔ ‖K.plane x‖ ≠ 1)
    (hUG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U) :
    ∃ m : K.piece.restrict U hUG → X.toPiece, Piece.IsPart m ∧
      Piece.CarriesField m (fun x : U => normalField K.normal (K.base x.1).2) X.complexField ∧
      ∀ x : U, (‖K.plane x.1‖ < 1 → m x = k x.1) ∧ (1 < ‖K.plane x.1‖ → m x = k' x.1) := by
  let A : Opens K.piece := ⟨{x | ‖K.plane x‖ < 1},
    isOpen_lt contMDiff_plane.continuous.norm continuous_const⟩
  let B : Opens K.piece := ⟨{x | 1 < ‖K.plane x‖},
    isOpen_lt continuous_const contMDiff_plane.continuous.norm⟩
  have hA : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ A, g • x ∈ A := fun g x hx => by
    show ‖(K.base (g • x)).1‖ < 1
    rwa [base_smul]
  have hB : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ B, g • x ∈ B := fun g x hx => by
    show 1 < ‖(K.base (g • x)).1‖
    rwa [base_smul]
  have hsum : Piece.IsSum (L := K.piece.restrict A hA) (R := K.piece.restrict B hB)
      (X := K.piece.restrict U hUG) (fun x : A => (⟨x.1, (hU _).2 x.2.ne⟩ : U))
      fun x : B => (⟨x.1, (hU _).2 (ne_of_gt x.2)⟩ : U) := by
    refine ⟨Piece.isEmbedding_codRestrict (Piece.isEmbedding_val A hA) U hUG _,
      Piece.isEmbedding_codRestrict (Piece.isEmbedding_val B hB) U hUG _,
      disjoint_range_iff.2 fun x y hxy => ?_, fun z : U => ?_⟩
    · have h1 : ‖K.plane (Subtype.val (p := (· ∈ A)) x)‖ < 1 := Subtype.prop (p := (· ∈ A)) x
      have h2 : 1 < ‖K.plane (Subtype.val (p := (· ∈ B)) y)‖ := Subtype.prop (p := (· ∈ B)) y
      exact lt_asymm h1 (h2.trans_eq (congrArg (fun z : U => ‖K.plane z.1‖) hxy).symm)
    · rcases lt_or_gt_of_ne ((hU _).1 z.2) with hz | hz
      exacts [.inl ⟨(⟨z.1, hz⟩ : A), rfl⟩, .inr ⟨(⟨z.1, hz⟩ : B), rfl⟩]
  have hvA := Piece.isEmbedding_val A hA
  have hvB := Piece.isEmbedding_val B hB
  have h1 : Disjoint (range (k ∘ (Subtype.val : A → K.piece)))
      (range (k' ∘ (Subtype.val : B → K.piece))) :=
    h.mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  refine ⟨_, hsum.isPart_elim (hk.isPart.comp hvA.isPart) (hk'.isPart.comp hvB.isPart) h1,
    hsum.carriesField_elim (hk.isPart.comp hvA.isPart).contMDiff
      (hk'.isPart.comp hvB.isPart).contMDiff (hk.carriesField.comp (hvA.carriesField fun _ => rfl)
        hk.isPart hvA.isPart) (hk'.carriesField.comp (hvB.carriesField fun _ => rfl) hk'.isPart
          hvB.isPart), fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact hsum.elim_left (k ∘ (Subtype.val : A → K.piece)) _ (⟨x.1, hx⟩ : A)
  · exact hsum.elim_right _ (k' ∘ (Subtype.val : B → K.piece)) (⟨x.1, hx⟩ : B)

/-- **Two necks are cut and joined crosswise** by means of a piece `W` with the first new neck. -/
theorem IsCrossing.exists_isExchange (h : K.IsCrossing k k' O) (hX : X.IsConnected)
    (hk : K.IsIn X k) (hk' : K.IsIn X k') {W : Piece (Fin 2 → ℤˣ) pairTwist} {w : W → ℍ[ℝ]}
    (hw : Piece.IsField w) {c₀ : K.piece → W} (hc₀ : Piece.IsPart c₀) {m : K.cut hc₀ → X.toPiece}
    (hm : K.IsJoint k k' w hc₀ m) (hmO : ∀ x, m x ∈ O 0) :
    ∃ (ν : Type) (_ : Fintype ν) (i : ν) (a b : ν → K.piece → X.toPiece) (V : Opens X.toPiece)
      (hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V) (Y : TwistedSpace)
      (c : ν → K.piece → Y.toPiece) (ι : X.toPiece.restrict V hV → Y.toPiece) (s : W → Y.toPiece),
      (a i = k ∧ b i = k' ∧ ∀ j ≠ i, a j = k' ∧ b j = k) ∧ K.IsCut a b V ∧
      Piece.HasEnds (V := X.toPiece.restrict V hV) (fun x : V => X.time x.1) ∧
      K.IsExchange a b c ι ∧ Y.IsConnected ∧ Piece.IsPart s ∧
      Piece.CarriesField s w Y.complexField ∧ (∀ x, c i x = s (c₀ x)) ∧
      (∀ (x : V) y, ι x = s y → x.1 ∈ range m) ∧ ∀ j ≠ i, Disjoint (range (c j)) (range s) := by
  have hU : ∀ x, c₀ x ∈ K.outside hc₀ ↔ ‖K.plane x‖ ≠ 1 := fun x =>
    not_congr hc₀.injective.mem_set_image
  by_cases hS : ∃ S : Set X.toPiece, Piece.IsSide (K.between k k') S ∧ O 0 ⊆ S ∧
    Disjoint S (O 1) ∧ Disjoint S (O 2)
  · obtain ⟨S, hS, hS0, hS1, hS2⟩ := hS
    obtain ⟨V, rfl⟩ : ∃ V : Opens X.toPiece, S = V := ⟨⟨S, hS.isOpen⟩, rfl⟩
    have hab : K.IsCut (fun _ : Unit => k) (fun _ => k') V :=
      ⟨fun _ => h.isPart_left, fun _ => h.isPart_right, fun _ _ hx => hS0 (h.left_inner hx),
        fun _ _ hx => hS0 (h.right_outer hx), fun _ _ hx => ⟨fun h1 => (hS.subset h1 _ hx).1 rfl,
          fun h1 => (hS.subset h1 _ hx).2 rfl⟩, fun _ => .inr fun x hx h1 =>
            disjoint_left.1 hS1 h1 (h.left_outer hx), fun _ => .inr fun x hx h1 =>
              disjoint_left.1 hS2 h1 (h.right_inner hx), fun hy =>
                (mem_or_of_mem_closure hS hy).imp_right fun h1 => ⟨(), h1⟩⟩
    obtain ⟨Y, ι, s, h1, h2, h3, h4, h5⟩ := hab.exists_isExchange (h.hasEnds hX hS)
      (c := fun _ => c₀) (fun _ => hc₀) (fun _ => hU) (fun y hy => ⟨(), not_not.1 hy⟩)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) hw.contMDiff hw.mul_self hw.smul
      (fun _ => hm.carriesField_neck) hm.isPart (fun x => hS0 (hmO x)) hm.carriesField fun _ x hx =>
        ⟨hm.apply_inner x hx, hm.apply_outer x hx⟩
    refine ⟨Unit, inferInstance, (), _, _, V, hS.smul_mem, Y, _, ι, s,
      ⟨rfl, rfl, fun j hj => absurd rfl hj⟩, hab, h.hasEnds hX hS, h1,
      h.isConnected hX hS hab h1 (i := ()) rfl fun D _ _ _ x _ =>
        ⟨disjoint_left.1 hS1 x.2, disjoint_left.1 hS2 x.2⟩, h2, h3, fun _ => rfl, fun x y hxy => ?_,
      fun j hj => absurd rfl hj⟩
    obtain ⟨hy, h6⟩ := h5 x y hxy
    exact ⟨_, h6⟩
  · obtain ⟨V, hVM⟩ : ∃ V : Opens X.toPiece, (V : Set X.toPiece) = K.between k k' :=
      ⟨⟨_, h.isSide_between.isOpen⟩, rfl⟩
    have hV : Piece.IsSide (K.between k k') V := hVM ▸ h.isSide_between
    have hVO : ∀ i, ∀ x ∈ O i, x ∈ V := fun i x hx => hVM.superset ((h.isOutlet i).subset hx)
    have hab : K.IsCut ![k, k'] ![k', k] V := by
      refine ⟨Fin.forall_fin_two.2 ⟨h.isPart_left, h.isPart_right⟩,
        Fin.forall_fin_two.2 ⟨h.isPart_right, h.isPart_left⟩, Fin.forall_fin_two.2 ⟨fun hx =>
          hVO 0 _ (h.left_inner hx), fun hx => hVO 2 _ (h.right_inner hx)⟩,
        Fin.forall_fin_two.2 ⟨fun hx => hVO 0 _ (h.right_outer hx), fun hx =>
          hVO 1 _ (h.left_outer hx)⟩, Fin.forall_fin_two.2 ⟨fun hx => ?_, fun hx => ?_⟩,
        Fin.forall_fin_two.2 ⟨.inl ⟨1, rfl⟩, .inl ⟨0, rfl⟩⟩,
        Fin.forall_fin_two.2 ⟨.inl ⟨1, rfl⟩, .inl ⟨0, rfl⟩⟩, fun hy =>
          (mem_or_of_mem_closure hV hy).imp_right fun h1 => ⟨0, h1⟩⟩
      · exact ⟨fun h1 => (hV.subset h1 _ hx).1 rfl, fun h1 => (hV.subset h1 _ hx).2 rfl⟩
      · exact ⟨fun h1 => (hV.subset h1 _ hx).2 rfl, fun h1 => (hV.subset h1 _ hx).1 rfl⟩
    obtain ⟨S, l, r, hS'⟩ := Piece.exists_sum W K.piece
    have hl := hS'.left.isPart.comp hc₀
    have hr := hS'.right.isPart
    have hlr := disjoint_range_iff.1 hS'.disjoint
    let U : Opens S := K.outside hl ⊓ K.outside hr
    have hUG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U := fun g x hx =>
      ⟨K.smul_mem_outside hl g x hx.1, K.smul_mem_outside hr g x hx.2⟩
    have hlU : ∀ x, x ∈ K.outside hc₀ ↔ l x ∈ U := fun x =>
      ⟨fun hx => ⟨fun ⟨y, hy, hyx⟩ => hx ⟨y, hy, hS'.left.injective hyx⟩, fun ⟨y, _, hyx⟩ =>
        hlr x y hyx.symm⟩, fun hx ⟨y, hy, hyx⟩ => hx.1 ⟨y, hy, congrArg l hyx⟩⟩
    let N : Opens K.piece := ⟨{x | ‖K.plane x‖ ≠ 1},
      isOpen_ne_fun contMDiff_plane.continuous.norm continuous_const⟩
    have hNG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ N, g • x ∈ N := fun g x hx => by
      show ‖(K.base (g • x)).1‖ ≠ 1
      rwa [base_smul]
    have hrU : ∀ x, x ∈ N ↔ r x ∈ U := fun x =>
      ⟨fun hx => ⟨fun ⟨y, _, hyx⟩ => hlr _ x hyx, fun ⟨y, hy, hyx⟩ => hx (hr.injective hyx ▸ hy)⟩,
        fun hx hx1 => hx.2 ⟨x, hx1, rfl⟩⟩
    obtain ⟨g, hg, hgw, hgk⟩ := exists_halves hk' hk h.disjoint.symm (U := N) (fun _ => Iff.rfl) hNG
    have hT := hS'.restrict hUG (K.smul_mem_outside hc₀) hNG hlU hrU
    have hmg : Disjoint (range m) (range g) := disjoint_range_iff.2 fun x (y : N) hxy => by
      rcases lt_or_gt_of_ne y.2 with hy | hy
      · exact hm.right_notMem hy.le ⟨x, hxy.trans ((hgk y).1 hy)⟩
      · exact hm.left_notMem hy.le ⟨x, hxy.trans ((hgk y).2 hy)⟩
    have h1 := hT.isPart_elim hm.isPart hg hmg
    let v : S → ℍ[ℝ] := hS'.elim w fun x => normalField K.normal (K.base x).2
    have hvl : ∀ x, v (l x) = w x := hS'.elim_left _ _
    have hvr : ∀ x, v (r x) = normalField K.normal (K.base x).2 := hS'.elim_right _ _
    have hv : Piece.IsField v := Piece.isField_of_carriesField fun z => by
      rcases hS'.mem_or z with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨W, l, w, hS'.left.isPart, hS'.left.carriesField hvl, hw, x, rfl⟩
      · exact ⟨K.piece, r, _, hr, hS'.right.carriesField hvr,
          hk.carriesField.isField hk.isPart X.isField, x, rfl⟩
    have hd : Disjoint (range (l ∘ c₀)) (range r) :=
      hS'.disjoint.mono_left (range_comp_subset_range _ _)
    obtain ⟨Y, ι, s, e1, e2, e3, e4, e5⟩ := hab.exists_isExchange (h.hasEnds hX hV) (U := U)
      (hU := hUG) (m := hT.elim m g) (c := ![l ∘ c₀, r]) (Fin.forall_fin_two.2 ⟨hl, hr⟩)
      (Fin.forall_fin_two.2 ⟨fun x => (hlU _).symm.trans (hU x), fun x => (hrU x).symm⟩)
      (fun y hy => by
        rcases not_and_or.1 hy with h1 | h1
        exacts [⟨0, not_not.1 h1⟩, ⟨1, not_not.1 h1⟩])
      (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => hd⟩,
        Fin.forall_fin_two.2 ⟨fun _ => hd.symm, fun h => absurd rfl h⟩⟩)
      (w := v) hv.contMDiff hv.mul_self hv.smul (Fin.forall_fin_two.2
        ⟨(hS'.left.carriesField hvl).comp hm.carriesField_neck hS'.left.isPart hc₀,
          hS'.right.carriesField hvr⟩)
      h1 (fun z => by
        rcases hT.mem_or z with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · exact (hT.elim_left m g x).symm ▸ hVO 0 _ (hmO x)
        · rcases lt_or_gt_of_ne y.2 with hy | hy
          · exact (hT.elim_right m g y).symm ▸ ((hgk y).1 hy).symm ▸ hVO 2 _ (h.right_inner hy)
          · exact (hT.elim_right m g y).symm ▸ ((hgk y).2 hy).symm ▸ hVO 1 _ (h.left_outer hy))
      (hT.carriesField_elim hm.isPart.contMDiff hg.contMDiff
        ((funext fun x : K.outside hc₀ => hvl x.1).symm ▸ hm.carriesField)
        ((funext fun x : N => hvr x.1).symm ▸ hgw))
      (Fin.forall_fin_two.2 ⟨fun x hx =>
        ⟨fun h1 => (hT.elim_left m g ⟨c₀ x, (hlU _).2 hx⟩).trans (hm.apply_inner x _ h1),
          fun h1 => (hT.elim_left m g ⟨c₀ x, (hlU _).2 hx⟩).trans (hm.apply_outer x _ h1)⟩,
        fun x hx => ⟨fun h1 => (hT.elim_right m g ⟨x, (hrU _).2 hx⟩).trans ((hgk _).1 h1),
          fun h1 => (hT.elim_right m g ⟨x, (hrU _).2 hx⟩).trans ((hgk _).2 h1)⟩⟩)
    refine ⟨Fin 2, inferInstance, 0, _, _, V, hV.smul_mem, Y, _, ι, s ∘ l,
      ⟨rfl, rfl, fun j hj => ?_⟩, hab, h.hasEnds hX hV, e1,
      h.isConnected hX hV hab e1 (i := 0) rfl fun D hDc hDG h0 x hx =>
        h.notMem_of_two hV hab e1 hS hDc hDG h0 hx, e2.comp hS'.left.isPart,
      e3.comp (hS'.left.carriesField hvl) e2 hS'.left.isPart, fun _ => rfl, fun x y hxy => ?_,
      fun j hj => ?_⟩
    · obtain rfl := Fin.eq_one_of_ne_zero j hj
      exact ⟨rfl, rfl⟩
    · obtain ⟨hy, h6⟩ := e5 x (l y) hxy
      exact ⟨_, (hT.elim_left m g ⟨y, (hlU _).2 hy⟩).symm.trans h6⟩
    · obtain rfl := Fin.eq_one_of_ne_zero j hj
      exact disjoint_range_iff.2 fun x y hxy => hlr y x (e2.injective hxy).symm

end SurfaceNeck

end FurtherProofs.PropertyP
