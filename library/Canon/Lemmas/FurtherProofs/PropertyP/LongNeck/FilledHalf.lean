/-
Another half in the place of a half.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.PartHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Refill

/-!
# Halves from fillings

A piece `P` contains a half `R` without torus ends.  The piece `W` is the same outside the half and
on its neck, but something else inside, where it has torus ends.  Then the inside of `W` is a half
with the same neck, and `W` is the piece `P` with this half in the place of `R`.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_isRefill`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The torus ends of an open part which contains them. -/
theorem IsTorusTime.exists_restrict {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} {κ : Type*}
    {τ : X → ℝ} {Φ : κ → TorusEnd X.frame G} (h : IsTorusTime τ Φ) {U : Opens X} [Nonempty U]
    (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) (hτ : ∀ x, 0 < τ x → x ∈ U) :
    ∃ Ψ : κ → TorusEnd (X.restrict U hU).frame G,
      IsTorusTime (M := X.restrict U hU) (fun x : U => τ x) Ψ ∧
      (∀ k t y, 0 < t → Subtype.val (p := (· ∈ U)) ((Ψ k).toFun (t, y)) = (Φ k).toFun (t, y)) ∧
      ∀ k, (Ψ k).length = (Φ k).length := by
  have : Nonempty (X.restrict U hU) := inferInstanceAs (Nonempty U)
  obtain ⟨j, hj, hjs, hjt, hji⟩ := (Piece.isEmbedding_val U hU).exists_identification
  have h1 : ∀ x : U, j x = x := fun x => congrFun hj x
  have h2 : ∀ x : U, j.symm x = x := fun x => by
    rw [← h1 x]
    exact j.left_inv (hjs.superset (mem_univ _))
  have h3 : ∀ k t y, 0 < t → (Φ k).toFun (t, y) ∈ U := fun k t y ht =>
    hτ _ (ht.trans_eq (h.height k t y ht).symm)
  let Ψ (k : κ) : TorusEnd (X.restrict U hU).frame G := (Φ k).map hji.symm (fun g x hx => by
    have h4 : x ∈ U := by
      have h5 : x ∈ range (Subtype.val : U → X) := hjt.subset hx
      rwa [Subtype.range_coe] at h5
    exact (h2 ⟨g • x, hU g x h4⟩).trans (congrArg (g • ·) (h2 ⟨x, h4⟩)).symm) fun t y ht =>
      hjt.superset ⟨⟨_, h3 k t y ht⟩, rfl⟩
  have h4 : ∀ k t y (ht : 0 < t), (Ψ k).toFun (t, y) = (⟨_, h3 k t y ht⟩ : U) := fun k t y ht =>
    h2 ⟨_, h3 k t y ht⟩
  refine ⟨Ψ, ⟨h.contMDiff.comp contMDiff_subtype_val, fun g x => h.smul g x.1, fun k t y ht => ?_,
    fun x hx => ?_, fun k l t x y ht hkl => ?_⟩, fun k t y ht => congrArg Subtype.val (h4 k t y ht),
    fun _ => rfl⟩
  · rw [h4 k t y ht]
    exact h.height k t y ht
  · obtain ⟨k, y, hy⟩ := h.exists_eq x.1 hx
    exact ⟨k, y, (h4 k _ y hx).trans (Subtype.ext hy)⟩
  · rw [h4 k t x ht, h4 l t y ht] at hkl
    exact h.disjoint k l t x y ht (congrArg Subtype.val hkl)

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {P W : Piece (Fin 2 → ℤˣ) pairTwist}

/-- **Another half in the place of a half.**  The map `μ` identifies the part `O` of `W` with a part
of `P` which contains the neck of the half `R`.  In `W` the inside of the neck is open and, but for
the torus ends, compact, and from everywhere inside one gets to the torus ends.  Then the inside is
a half `R'` with the same neck, from the time `b` on. -/
theorem exists_isRefill [Nonempty N] {R : TwistedHalf f A c} (hR : R.card = 0)
    {τ : R.toPiece → P} (hτ : Piece.IsPart τ) {s : P → ℍ[ℝ]}
    (hτs : Piece.CarriesField τ R.complexField s) {O : Opens W}
    {hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O} {μ : W → P} (hμ : Piece.IsPartOn μ O)
    {w : W → ℍ[ℝ]} (hw : Piece.IsField w)
    (hμw : Piece.CarriesField (X := W.restrict O hO) (fun x : O => μ x) (fun x : O => w x) s)
    {t : W → ℝ} {n : ℕ} {Φ : Fin n → TorusEnd W.frame (Fin 2 → ℤˣ)} (ht : IsTorusTime t Φ)
    (hwt : ∃ C r, ∀ x, r < t x → (∀ i, ‖frameDeriv W.frame i w x‖ ≤ C) ∧
      leftCommutator W.isLocalFrameOn w x = 0)
    (hτO : ∀ z, 0 < R.neckTime z → τ z ∈ μ '' O) {a : ℝ} (ha : 0 < a)
    (hI : IsOpen {x | x ∈ O → μ x ∈ τ '' {z | R.neckTime z < a}})
    (htI : ∀ x ∈ O, 0 < t x → μ x ∈ τ '' {z | R.neckTime z < a})
    (hj : ∀ x, (x ∈ O → μ x ∈ τ '' {z | R.neckTime z < a}) → ∀ r, ∃ y, r < t y ∧
      JoinedIn {x | x ∈ O → μ x ∈ τ '' {z | R.neckTime z < a}} x y)
    (hc : ∀ r, ∃ M, IsCompact M ∧ ∀ x, t x ≤ r → (x ∈ O → μ x ∈ closure (range τ)) → x ∈ M)
    {b : ℝ≥0} (hab : a < b) :
    ∃ (R' : TwistedHalf f A c) (τ' : R'.toPiece → W) (r : ℝ), R'.card = n ∧
      IsRefill (R := R.later b) s w τ τ' μ ∧ range τ' = {x | x ∈ O → μ x ∈ range τ} ∧
      0 ≤ r ∧ (∀ x, R'.time x = lateTime (t (τ' x) - r)) ∧
      (∀ t y, 0 < t → τ' (R'.neck (t, y)) ∈ O ∧
        μ (τ' (R'.neck (t, y))) = τ ((R.later b).neck (t, y))) ∧
      ∀ k, ∃ l, (R'.ends k).length = (Φ l).length ∧
        ∀ t y, 0 < t → τ' ((R'.ends k).toFun (t, y)) = (Φ l).toFun (t + (r + 2), y) := by
  have hσc : Continuous R.neckTime := R.isNeckTimeFunction.contMDiff.continuous
  have hσG := R.isNeckTimeFunction.smul
  set I : Set W := {x | x ∈ O → μ x ∈ τ '' {z | R.neckTime z < a}}
  have hIτ : ∀ x ∈ I, x ∈ O → μ x ∈ range τ := fun x hx hxO => image_subset_range _ _ (hx hxO)
  -- the part of `W` inside
  have hZ : IsOpen {x | x ∈ O → μ x ∈ range τ} := by
    convert hI.union (hμ.contMDiffOn.continuousOn.isOpen_inter_preimage hμ.isOpen
      hτ.isOpenEmbedding.isOpen_range) using 1
    ext x
    refine ⟨fun hx => (em (x ∈ O)).symm.imp (fun h1 h2 => (h1 h2).elim) fun h1 => ⟨h1, hx h1⟩, ?_⟩
    rintro (hx | hx)
    · exact hIτ x hx
    · exact fun _ => hx.2
  let Z : Opens W := ⟨_, hZ⟩
  have hOG : ∀ (g : Fin 2 → ℤˣ) (x : W), g • x ∈ O → x ∈ O := fun g x hx => by
    simpa using hO g⁻¹ _ hx
  have hZG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ Z, g • x ∈ Z := fun g x hx hgx => by
    obtain ⟨y, hy⟩ := hx (hOG g x hgx)
    exact ⟨g • y, by rw [hτ.map_smul, hy, hμ.map_smul g (hOG g x hgx)]⟩
  -- the neck inside
  let V : Opens R.toPiece := ⟨{x | 0 < R.neckTime x}, isOpen_lt continuous_const hσc⟩
  have hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V := fun g x hx => lt_of_lt_of_eq hx (hσG g x).symm
  let U : Opens P := ⟨τ '' V, hτ.isOpenEmbedding.isOpenMap _ V.2⟩
  have hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨g • x, hV g x hx, hτ.map_smul g x⟩
  have hμ' : Piece.IsPart (X := W.restrict O hO) fun x : O => μ x :=
    Piece.isPartOn_iff_isPart_restrict.1 hμ
  obtain ⟨r, hr, hr1, hr2⟩ := hμ'.exists_inverse hμw U hU (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hτO x hx
    exact ⟨⟨y, hy⟩, hyx⟩)
  have hv := Piece.isEmbedding_val V hV
  have hv' := Piece.isEmbedding_val O hO
  have h1 := (hτ.comp hv.isPart).codRestrict (hτs.comp (hv.carriesField
    (s := fun x : V => R.complexField x) (s' := R.complexField) fun _ => rfl) hτ hv.isPart) U hU
      fun x : V => mem_image_of_mem τ x.2
  let ψ (x : V) : O := r ⟨τ x, mem_image_of_mem τ x.2⟩
  have hψμ : ∀ x : V, μ (ψ x) = τ x := fun x => hr ⟨τ x, _⟩
  have h2 := (hv'.isPart.comp (hr1.comp h1.1)).codRestrict ((hv'.carriesField
    (s := fun x : O => w x) (s' := w) fun _ => rfl).comp (hr2.comp h1.2 hr1 h1.1) hv'.isPart
      (hr1.comp h1.1)) Z hZG fun (x : V) _ => ⟨x, (hψμ x).symm⟩
  let x₀ : V := ⟨R.neck (1, Classical.arbitrary N), by
    show 0 < R.neckTime _
    rw [R.isProductEnd.height _ (by norm_num)]
    norm_num⟩
  let φ' (x : V) : Z := ⟨ψ x, fun _ => ⟨x, (hψμ x).symm⟩⟩
  let φ (x : R.toPiece) : W.restrict Z hZG :=
    if hx : 0 < R.neckTime x then φ' ⟨x, hx⟩ else φ' x₀
  have hφ' : (fun x : V => φ x) = φ' := funext fun x => dif_pos x.2
  have hφ : Piece.IsPartOn φ {x | 0 < R.neckTime x} :=
    (Piece.isPartOn_iff_isPart_restrict (U := V) (hU := hV)).2 ((congrArg
      (Piece.IsPart (X := R.toPiece.restrict V hV) (Y := W.restrict Z hZG)) hφ').mpr h2.1)
  have hφμ : ∀ x, 0 < R.neckTime x → (φ x).1 ∈ O ∧ μ (φ x).1 = τ x := fun x hx => by
    have h3 : φ x = φ' ⟨x, hx⟩ := dif_pos hx
    rw [h3]
    exact ⟨(ψ ⟨x, hx⟩).2, hψμ ⟨x, hx⟩⟩
  have hφw := (congrArg (Piece.CarriesField (X := R.toPiece.restrict V hV) (Y := W.restrict Z hZG)
    · _ _) hφ').mpr h2.2
  have hφS : ∀ {S : Set R.toPiece}, (∀ x ∈ S, 0 < R.neckTime x) → ∀ x : Z,
      x ∈ φ '' S ↔ x.1 ∈ O ∧ μ x ∈ τ '' S := fun {S} hS x => by
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(hφμ z (hS z hz)).1, z, hz, (hφμ z (hS z hz)).2.symm⟩
    · rintro ⟨hx, z, hz, hzx⟩
      exact ⟨z, hz, Subtype.ext (hμ.injOn (hφμ z (hS z hz)).1 hx ((hφμ z (hS z hz)).2.trans hzx))⟩
  have hφI : ∀ x : Z, x ∈ φ '' {x | a ≤ R.neckTime x} ↔ x.1 ∉ I := fun x => by
    refine (hφS (S := {x | a ≤ R.neckTime x}) (fun x hx => ha.trans_le hx) x).trans ⟨?_, ?_⟩
    · rintro ⟨hx, z, hz, hzx⟩ hxI
      obtain ⟨y, hy, hyx⟩ := hxI hx
      obtain rfl := hτ.injective (hyx.trans hzx.symm)
      exact not_lt.2 (show a ≤ R.neckTime y from hz) hy
    · intro hx
      by_cases hxO : x.1 ∈ O
      · obtain ⟨z, hz⟩ := x.2 hxO
        exact ⟨hxO, z, show a ≤ R.neckTime z from not_lt.1 fun h3 => hx fun _ => ⟨z, h3, hz⟩, hz⟩
      · exact (hx fun h3 => (hxO h3).elim).elim
  -- compact sets
  have hcore : ∀ ρ, IsCompact {x | R.neckTime x ≤ ρ} := fun ρ => by
    refine (R.isCompact_le (max ρ 0)).of_isClosed_subset (isClosed_le hσc continuous_const)
      fun x hx => ⟨(not_lt.1 fun h3 => ?_ : R.time x ≤ 0).trans (le_max_right _ _),
        (show R.neckTime x ≤ ρ from hx).trans (le_max_left _ _)⟩
    obtain ⟨k, -⟩ := R.exists_toFun_eq x h3
    exact Fin.elim0 (hR ▸ k)
  have hOcl : ∀ ρ, IsClosed {x | x ∈ O → μ x ∈ τ '' {x | R.neckTime x ≤ ρ}} := fun ρ => by
    have h3 := hμ.contMDiffOn.continuousOn.isOpen_inter_preimage hμ.isOpen
      ((hcore ρ).image hτ.contMDiff.continuous).isClosed.isOpen_compl
    convert h3.isClosed_compl using 1
    ext x
    simp [imp_iff_not_or]
  have hφb := hφS (S := {x | b < R.neckTime x}) fun x hx => (ha.trans hab).trans hx
  have hZc : ∀ ρ, IsCompact {x : Z | t x ≤ ρ ∧ x ∉ φ '' {x | b < R.neckTime x}} := fun ρ => by
    obtain ⟨M, hM, hM'⟩ := hc ρ
    have h3 : Subtype.val '' {x : Z | t x ≤ ρ ∧ x ∉ φ '' {x | b < R.neckTime x}} =
        {x | t x ≤ ρ} ∩ {x | x ∈ O → μ x ∈ τ '' {x | R.neckTime x ≤ b}} := by
      ext x
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨hx.1, fun hxO => ?_⟩
        obtain ⟨z, hz⟩ := x.2 hxO
        exact ⟨z, show R.neckTime z ≤ b from not_lt.1 fun h3 =>
          hx.2 ((hφb x).2 ⟨hxO, z, h3, hz⟩), hz⟩
      · rintro ⟨hx, hx'⟩
        refine ⟨⟨x, fun h => image_subset_range _ _ (hx' h)⟩, ⟨hx, fun h => ?_⟩, rfl⟩
        obtain ⟨hxO, z, hz, hzx⟩ := (hφb _).1 h
        obtain ⟨y, hy, hyx⟩ := hx' hxO
        obtain rfl := hτ.injective (hyx.trans hzx.symm)
        exact not_lt.2 (show R.neckTime y ≤ b from hy) hz
    refine Topology.IsInducing.subtypeVal.isCompact_iff.2 (h3 ▸ hM.of_isClosed_subset
      ((isClosed_le ht.contMDiff.continuous continuous_const).inter (hOcl b)) fun x hx =>
        hM' x hx.1 fun h => subset_closure (image_subset_range _ _ (hx.2 h)))
  have : Nonempty Z := ⟨φ' x₀⟩
  have : Nonempty (W.restrict Z hZG) := ⟨φ' x₀⟩
  have hE : Piece.IsEndField (V := W.restrict Z hZG) (fun x : Z => w x) fun x : Z => t x := by
    obtain ⟨C, r₁, hr₁⟩ := hwt
    obtain ⟨M, hM, hM'⟩ := hc r₁
    choose D hD using fun i => hM.exists_bound_of_continuousOn (contMDiff_frameDeriv
      (contMDiffOn_univ.1 (W.isLocalFrameOn.contMDiffOn i)) hw.contMDiff).continuous.continuousOn
    obtain ⟨j, hj, hjs, -, hji⟩ := (Piece.isEmbedding_val Z hZG).exists_identification
    have h3 : ∀ x : Z, j x = x := fun x => congrFun hj x
    have h4 : ∀ i (x : Z), frameDeriv (W.restrict Z hZG).frame i (fun x : Z => w x) x =
        frameDeriv W.frame i w x := fun i x => by
      refine (frameDeriv_eq_of_identification hji isOpen_univ hjs.superset hw.contMDiff
        (fun y _ => congrArg w (h3 y).symm) (mem_univ x) i).trans ?_
      rw [h3]
    refine ⟨hw.contMDiff.comp contMDiff_subtype_val, fun x => hw.mul_self x.1,
      fun g x => hw.smul g x.1, ⟨max C (∑ i, |D i|), fun i x => ?_⟩, r₁, fun x hx => ?_⟩
    · refine (congrArg norm (h4 i x)).trans_le ?_
      rcases le_or_gt (t x.1) r₁ with h5 | h5
      · exact (hD i x.1 (hM' x.1 h5 fun h => subset_closure (x.2 h))).trans ((le_abs_self _).trans
          ((Finset.single_le_sum (f := fun i => |D i|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ i)).trans (le_max_right _ _)))
      · exact ((hr₁ x.1 h5).1 i).trans (le_max_left _ _)
    · exact (leftCommutator_comp (he := W.isLocalFrameOn)
        (he' := (W.restrict Z hZG).isLocalFrameOn) hji hw.contMDiff (s' := fun x : Z => w x)
        (fun y _ => congrArg w (h3 y)) (hjs.superset (mem_univ x))).symm.trans
          ((congrArg (leftCommutator W.isLocalFrameOn w) (h3 x)).trans (hr₁ x.1 hx).2)
  obtain ⟨Ψ, hΨ, hΨΦ, hΨl⟩ := ht.exists_restrict hZG fun x hx hxO =>
    image_subset_range _ _ (htI x hxO hx)
  obtain ⟨R', ι, ρ, h3, h4, h5, h6, h7, h8, h9, h10⟩ := R.exists_half_of_carriesField hφ hφw hΨ hE
    ha hab ((congrArg IsClosed (Set.ext hφI)).mpr
      (hI.preimage continuous_subtype_val).isClosed_compl)
    (fun x hx => not_lt.1 fun h3 => (hφI (φ x)).1 ⟨x, hx, rfl⟩ fun hxO => htI _ hxO h3) hZc
    fun x hx ρ => by
      obtain ⟨y, hy, γ, hγ⟩ := hj x.1 (not_not.1 fun h3 => hx ((hφI x).2 h3)) ρ
      exact ⟨⟨y, hIτ y (γ.target ▸ hγ 1)⟩, hy, ⟨⟨fun s => ⟨γ s, hIτ _ (hγ s)⟩, by fun_prop⟩,
        Subtype.ext γ.source, Subtype.ext γ.target⟩, fun s h => (hφI _).1 h (hγ s)⟩
  have hZ' := Piece.isEmbedding_val Z hZG
  let τ' (x : R'.toPiece) : W := (ι x).1
  have hτ' : Piece.IsPart τ' := hZ'.isPart.comp h4
  have hτr : range τ' = {x | x ∈ O → μ x ∈ range τ} := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨y, rfl⟩
      exact (ι y).2
    · obtain ⟨y, hy⟩ := h5 (⟨x, hx⟩ : Z)
      exact ⟨y, congrArg Subtype.val hy⟩
  have hn : ∀ t y, 0 < t → τ' (R'.neck (t, y)) ∈ O ∧
      μ (τ' (R'.neck (t, y))) = τ ((R.later b).neck (t, y)) := fun t y ht => by
    have h11 : 0 < (R.later b).neckTime ((R.later b).neck (t, y)) :=
      ht.trans_eq ((R.later b).isProductEnd.height (t, y) ht).symm
    have h12 := hφμ ((R.later b).neck (t, y)) (by linarith [lateTime_pos_iff.1 h11, b.2])
    rwa [← h9 t y ht] at h12
  -- the core of the new half
  have hneck : ∀ {L : TwistedHalf f A c} {x : L.toPiece}, 1 / 4 < L.neckTime x →
      ∃ t y, 1 / 4 < t ∧ L.neck (t, y) = x := fun {L x} hx => by
    obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq x (by linarith)
    exact ⟨_, y, hx, hy⟩
  have hcore' : (τ' '' R'.core)ᶜ = {x | x ∈ O ∧ μ x ∉ τ '' (R.later b).core} := by
    ext x
    constructor
    · intro hx
      by_cases hxZ : x ∈ range τ'
      · obtain ⟨y, rfl⟩ := hxZ
        obtain ⟨t, u, ht, rfl⟩ := hneck (not_le.1 fun h => hx ⟨y, h, rfl⟩)
        have h11 := hn t u (by linarith)
        refine ⟨h11.1, ?_⟩
        rw [h11.2, hτ.injective.mem_set_image]
        exact fun h12 => ht.not_ge (((R.later b).isProductEnd.height (t, u) (by
          linarith)).symm.trans_le h12)
      · rw [hτr] at hxZ
        by_cases hxO : x ∈ O
        · exact ⟨hxO, fun h => hxZ fun _ => image_subset_range _ _ h⟩
        · exact (hxZ fun h => (hxO h).elim).elim
    · rintro ⟨hxO, hx⟩ ⟨y, hy, rfl⟩
      obtain ⟨z, hz⟩ := (ι y).2 hxO
      obtain ⟨t, u, ht, rfl⟩ := hneck (L := R.later b) (not_le.1 fun h => hx ⟨z, h, hz⟩)
      have h11 := hn t u (by linarith)
      obtain rfl : R'.neck (t, u) = y := hτ'.injective (hμ.injOn h11.1 hxO (h11.2.trans hz))
      exact ht.not_ge ((R'.isProductEnd.height (t, u) (by linarith)).symm.trans_le hy)
  have hcl : IsClosed (τ '' (R.later b).core) := by
    refine (((hcore (b + 3)).of_isClosed_subset (isClosed_le
      (R.later b).isNeckTimeFunction.contMDiff.continuous continuous_const) fun x hx => ?_).image
        hτ.contMDiff.continuous).isClosed
    have h11 : lateTime (R.neckTime x - b) < 1 := lt_of_le_of_lt hx (by norm_num)
    rw [lateTime_lt_iff one_pos] at h11
    show R.neckTime x ≤ b + 3
    linarith
  have hop : IsOpen (τ' '' R'.core)ᶜ := hcore' ▸ hμ.contMDiffOn.continuousOn.isOpen_inter_preimage
    hμ.isOpen hcl.isOpen_compl
  have hsm : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ (τ' '' R'.core)ᶜ, g • x ∈ (τ' '' R'.core)ᶜ := by
    rintro g x hx ⟨y, hy, hyx⟩
    exact hx ⟨g⁻¹ • y, (R'.isNeckTimeFunction.smul g⁻¹ y).trans_le hy, by
      rw [hτ'.map_smul, hyx, inv_smul_smul]⟩
  have hsub : (τ' '' R'.core)ᶜ ⊆ O := fun x hx => (hcore'.subset hx).1
  refine ⟨R', τ', ρ, h3, ⟨hτ, hτ', (hZ'.carriesField (s := fun x : Z => w x) (s' := w) fun _ =>
    rfl).comp h6 hZ'.isPart h4, hμ.mono hop hsm hsub, fun x hx => (hcore'.subset hx).2,
    fun t y ht => (hn t y (by linarith)).2, hμw.mono hμ' (V := ⟨_, hop⟩) hsm hsub, ?_⟩, hτr, h7, h8, hn,
    fun k => ?_⟩
  · obtain ⟨M, hM, hM'⟩ := hc (ρ + 2)
    refine ⟨M, hM, fun x hx => ?_⟩
    rcases le_or_gt (t x) (ρ + 2) with h11 | h11
    · obtain ⟨hxO, h12⟩ := Classical.not_imp.1 fun h12 => hx (hM' x h11 h12)
      exact .inr ⟨hcore'.superset ⟨hxO, fun h => h12 (subset_closure (image_subset_range _ _ h))⟩,
        h12⟩
    · obtain ⟨y, rfl⟩ : x ∈ range τ' := hτr.superset fun hxO =>
        image_subset_range _ _ (htI x hxO (by linarith))
      exact .inl ⟨y, (lateTime_pos_iff.2 (by linarith)).trans_eq (h8 y).symm, rfl⟩
  · obtain ⟨l, hl, hl'⟩ := h10 k
    exact ⟨l, hl.trans (hΨl l), fun t y ht =>
      (congrArg Subtype.val (hl' t y)).trans (hΨΦ l _ y (by linarith))⟩

end TwistedHalf

end FurtherProofs.PropertyP
