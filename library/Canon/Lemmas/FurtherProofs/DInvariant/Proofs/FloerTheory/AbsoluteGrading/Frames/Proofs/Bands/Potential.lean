import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.Proofs.Bands.Cores
import Canon.Lemmas.FundamentalGroup.DiscBands
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.SideWords
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Order.CompletePartialOrder

/-!
# Paths off the cores of the band model

Pushing the bands into the disc sends every point of the complement of the cores to a region of
the disc cut along the chords: the outer region or one of the caps.  The cap `i` is entered from
the outer region through the band `H i`.  So a function on paths that counts crossings of bands
takes, on a path off the cores, a product of sides between the words of its two regions.

## Main definitions

* `FloerTheory.AbsoluteGrading.Bands.capWord g w`: the word of the region of a point of the disc.
* `FloerTheory.AbsoluteGrading.Bands.IsBandValue V`: the crossing functions on paths.
* `FloerTheory.AbsoluteGrading.Bands.track x`: the push of a point into the disc.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Bands.IsBandValue.mem_range_sideHom`: the
  theorem on paths. -/

open Set Function Metric Topology Real Surface.BandModel

open FurtherProofs.DInvariant.Surface.Johnson (genA genB)

open FundamentalGroup (DiscBands.push DiscBands.cut DiscBands.slab DiscBands.pushSquare)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Bands

open _root_.FloerTheory.AbsoluteGrading.Bands

open FurtherProofs.DInvariant

variable {g : ℕ}

/-- The bands are embedded. -/
theorem injective_band (g : ℕ) : ∀ x, Injective (band g x) := by
  rintro (j | j)
  · exact injective_bandV g _
  · exact injective_bandH g _

/-- Different bands are disjoint. -/
theorem disjoint_band (g : ℕ) :
    ∀ x y, x ≠ y → Disjoint (range (band g x)) (range (band g y)) := by
  rintro (j | j) (k | k) h
  · exact disjoint_range_bandV g fun e => h (by rw [Fin.rev_inj.1 e])
  · exact (disjoint_range_bandH_bandV g _ _).symm
  · exact disjoint_range_bandH_bandV g _ _
  · exact disjoint_range_bandH g fun e => h (by rw [Fin.rev_inj.1 e])

/-- The bands meet the disc in their two sides. -/
theorem band_inter_disc (g : ℕ) :
    ∀ x, range (band g x) ∩ range disc = band g x '' {p | p.2 = 0 ∨ p.2 = 1} := by
  rintro (j | j)
  · exact range_bandV_inter_range_disc g _
  · exact range_bandH_inter_range_disc g _

/-- The bands lie in the model. -/
theorem band_mem_carrier (g : ℕ) (x : Fin g ⊕ Fin g) (p : unitInterval × unitInterval) :
    band g x p ∈ carrier g :=
  .inr (mem_iUnion.2 ⟨x, p, rfl⟩)

/-- A band as a map into the model. -/
def bandIn (g : ℕ) (x : Fin g ⊕ Fin g) : C(unitInterval × unitInterval, ↥(carrier g)) :=
  ⟨fun p => ⟨band g x p, band_mem_carrier g x p⟩, (band g x).continuous.subtype_mk _⟩

/-- The crossing number of a band. -/
def bandGen {g : ℕ} : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g) :=
  Sum.elim (fun j => (genA j)⁻¹) genB

/-- A function on the paths of the model that counts the crossings of the bands. -/
structure IsBandValue (V : ∀ a b : ↥(carrier g), Path a b → FreeGroup (Fin g ⊕ Fin g)) : Prop where
  isCocycleOn : VanKampen.IsCocycleOn univ V
  disc_eq : ∀ {a b : ↥(carrier g)} (p : Path a b), (∀ t, (p t : ℂ × ℝ) ∈ range disc) → V _ _ p = 1
  band_eq : ∀ (x : Fin g ⊕ Fin g) (s : unitInterval) {a b : ↥(carrier g)} (p : Path a b),
    (∀ t, (p t : ℂ × ℝ) = band g x (s, t)) → V _ _ p = bandGen x

namespace IsBandValue

variable {V : ∀ a b : ↥(carrier g), Path a b → FreeGroup (Fin g ⊕ Fin g)}

/-- The function is multiplicative. -/
theorem map_trans (hV : IsBandValue V) {a b c : ↥(carrier g)} (p : Path a b) (q : Path b c) :
    V _ _ (p.trans q) = V _ _ p * V _ _ q :=
  hV.isCocycleOn.1 p q (fun _ => mem_univ _) fun _ => mem_univ _

/-- The function is invariant under homotopy. -/
theorem map_homotopic (hV : IsBandValue V) {a b : ↥(carrier g)} {p q : Path a b}
    (h : p.Homotopic q) : V _ _ p = V _ _ q :=
  hV.isCocycleOn.2 p q (fun _ => mem_univ _) (fun _ => mem_univ _)
    (Path.Homotopic.of_forall_eq (p' := p.subtypeMk fun _ => mem_univ _)
      (q' := q.subtypeMk fun _ => mem_univ _) (fun _ => rfl) (fun _ => rfl)
      (h.map ⟨fun x => (⟨x, mem_univ _⟩ : (univ : Set ↥(carrier g))), by fun_prop⟩))

/-- The value of the reversed path. -/
theorem map_symm (hV : IsBandValue V) {a b : ↥(carrier g)} (p : Path a b) :
    V _ _ p.symm = (V _ _ p)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← hV.map_trans, hV.map_homotopic ⟨(Path.Homotopy.reflTransSymm p).symm⟩,
    hV.isCocycleOn.refl (mem_univ _)]

/-- Through a band the value depends on the heights of the ends only. -/
theorem map_band (hV : IsBandValue V) (x : Fin g ⊕ Fin g) {a b : unitInterval × unitInterval}
    (q : Path a b) (ha : a.2 = 0 ∨ a.2 = 1) (hb : b.2 = 0 ∨ b.2 = 1) :
    V _ _ (q.map (bandIn g x).continuous) =
      (if a.2 = 0 then 1 else (bandGen x)⁻¹) * (if b.2 = 0 then 1 else bandGen x) := by
  have := unitInterval.simplyConnectedSpace_prod
  have hflat : ∀ {a b : unitInterval × unitInterval} (q : Path a b),
      (∀ t, (q t).2 = a.2) → (a.2 = 0 ∨ a.2 = 1) →
        V _ _ (q.map (bandIn g x).continuous) = 1 := fun q hq ha => hV.disc_eq _ fun t =>
    ((band_inter_disc g x).symm ▸ mem_image_of_mem _ (by rw [mem_ofPred_eq, hq]; exact ha) :
      band g x (q t) ∈ range (band g x) ∩ range disc).2
  have hup : ∀ s, V _ _ (((Path.refl s).prod
      (⟨⟨id, continuous_id⟩, rfl, rfl⟩ : Path (0 : unitInterval) 1)).map
        (bandIn g x).continuous) = bandGen x := fun s => hV.band_eq x s _ fun t => rfl
  have hI : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  let h := fun (u u' v : unitInterval) =>
    (PathConnectedSpace.somePath u u').prod (Path.refl v)
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp only at ha hb <;> subst ha hb
  · rw [hV.isCocycleOn.map_eq (bandIn g x) (fun _ => mem_univ _) q (h a₁ b₁ 0),
      hflat _ (fun t => rfl) (.inl rfl)]
    simp
  · rw [hV.isCocycleOn.map_eq (bandIn g x) (fun _ => mem_univ _) q
        ((h a₁ b₁ 0).trans ((Path.refl b₁).prod ⟨⟨id, continuous_id⟩, rfl, rfl⟩)),
      Path.map_trans, hV.map_trans, hflat _ (fun t => rfl) (.inl rfl), hup]
    simp
  · rw [hV.isCocycleOn.map_eq (bandIn g x) (fun _ => mem_univ _) q
        (((Path.refl a₁).prod (⟨⟨id, continuous_id⟩, rfl, rfl⟩ : Path (0 : unitInterval) 1)).symm.trans
          (h a₁ b₁ 0)),
      Path.map_trans, hV.map_trans, hflat (h a₁ b₁ 0) (fun t => rfl) (.inl rfl)]
    show V _ _ (((Path.refl a₁).prod
      (⟨⟨id, continuous_id⟩, rfl, rfl⟩ : Path (0 : unitInterval) 1)).map
        (bandIn g x).continuous).symm * 1 = _
    rw [hV.map_symm, hup]
    simp
  · rw [hV.isCocycleOn.map_eq (bandIn g x) (fun _ => mem_univ _) q (h a₁ b₁ 1),
      hflat _ (fun t => rfl) (.inr rfl)]
    simp

end IsBandValue

open Classical in
/-- **The word of a region**: `b j` on the cap of the handle `j.rev`, `1` elsewhere. -/
def capWord (g : ℕ) (w : ℂ) : FreeGroup (Fin g ⊕ Fin g) :=
  if h : ∃ i, 0 < chordSide g i w then genB h.choose.rev else 1

/-- The word of a cap. -/
theorem capWord_of_pos {i : Fin g} {w : ℂ} (hw : ‖w‖ ≤ 1) (h : 0 < chordSide g i w) :
    capWord g w = genB i.rev := by
  have he : ∃ i, 0 < chordSide g i w := ⟨i, h⟩
  have hi : he.choose = i := by
    by_contra hne
    exact (chordSide_lt_zero_of_nonneg (Ne.symm hne) hw he.choose_spec.le).not_gt h
  rw [capWord, dif_pos he, hi]

/-- The word of the outer region. -/
theorem capWord_of_neg {w : ℂ} (h : ∀ i, chordSide g i w < 0) : capWord g w = 1 :=
  dif_neg fun ⟨i, hi⟩ => (h i).not_gt hi

/-- A continuous sign without zeros is constant on the interval. -/
theorem pos_iff_pos_of_ne_zero {f : unitInterval → ℝ} (hf : Continuous f) (h : ∀ t, f t ≠ 0)
    (t t' : unitInterval) : 0 < f t ↔ 0 < f t' := by
  have key : ∀ t t', 0 < f t → 0 < f t' := fun t t' ht => by
    by_contra hn
    have : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
    obtain ⟨u, hu⟩ := intermediate_value_univ t' t hf ⟨not_lt.1 hn, ht.le⟩
    exact h u hu
  exact ⟨key t t', key t' t⟩

/-- The word of the region is constant along paths in the disc off the cores. -/
theorem capWord_eq_of_path {f : unitInterval → ℂ} (hf : Continuous f)
    (h : ∀ t, ‖f t‖ ≤ 1 ∧ (f t, (0 : ℝ)) ∉ cores g) : capWord g (f 0) = capWord g (f 1) := by
  have hiff : ∀ i, (0 < chordSide g i (f 0) ↔ 0 < chordSide g i (f 1)) := fun i =>
    pos_iff_pos_of_ne_zero (by fun_prop)
      (fun t e => (h t).2 ((disc_mem_cores_iff (h t).1).2 ⟨i, e⟩)) 0 1
  by_cases he : ∃ i, 0 < chordSide g i (f 0)
  · obtain ⟨i, hi⟩ := he
    rw [capWord_of_pos (h 0).1 hi, capWord_of_pos (h 1).1 ((hiff i).1 hi)]
  · rw [capWord, capWord, dif_neg he, dif_neg fun ⟨i, hi⟩ => he ⟨i, (hiff i).2 hi⟩]

/-- The push of a point into the disc is continuous in the time. -/
theorem continuous_push_left (g : ℕ) (x : ℂ × ℝ) :
    Continuous fun s => DiscBands.push (band g) s x := by
  by_cases h : ∃ y, x ∈ range (band g y)
  · obtain ⟨y, p, rfl⟩ := h
    simp only [FundamentalGroup.DiscBands.push_apply (injective_band g) (disjoint_band g)]
    refine (band g y).continuous.comp (continuous_const.prodMk (continuous_projIcc.comp ?_))
    unfold FundamentalGroup.DiscBands.pushHeight
    split_ifs <;> fun_prop
  · exact (continuous_const (y := x)).congr fun s =>
      (FundamentalGroup.DiscBands.push_of_forall_notMem s fun i hi => h ⟨i, hi⟩).symm

/-- The push keeps the model. -/
theorem push_mem_carrier (g : ℕ) (s : unitInterval) {x : ℂ × ℝ} (hx : x ∈ carrier g) :
    DiscBands.push (band g) s x ∈ carrier g := by
  by_cases h : ∃ y, x ∈ range (band g y)
  · obtain ⟨y, p, rfl⟩ := h
    rw [FundamentalGroup.DiscBands.push_apply (injective_band g) (disjoint_band g)]
    exact band_mem_carrier g _ _
  · rwa [FundamentalGroup.DiscBands.push_of_forall_notMem s fun i hi => h ⟨i, hi⟩]

/-- The end of the push of a point of the model lies in the disc. -/
theorem push_one_mem_disc (g : ℕ) {x : ℂ × ℝ} (hx : x ∈ carrier g) :
    DiscBands.push (band g) 1 x ∈ range disc := by
  by_cases h : ∃ y, x ∈ range (band g y)
  · obtain ⟨y, p, rfl⟩ := h
    rw [FundamentalGroup.DiscBands.push_apply (injective_band g) (disjoint_band g),
      FundamentalGroup.DiscBands.apply_mem_iff (injective_band g) (band_inter_disc g)]
    exact FundamentalGroup.DiscBands.pushSquare_one_snd p
  · rw [FundamentalGroup.DiscBands.push_of_forall_notMem _ fun i hi => h ⟨i, hi⟩]
    exact hx.resolve_right fun h' => h (mem_iUnion.1 h')

/-- The push keeps the complement of the cores. -/
theorem push_notMem_cores (g : ℕ) (s : unitInterval) {x : ℂ × ℝ} (hx : x ∉ cores g) :
    DiscBands.push (band g) s x ∉ cores g := by
  by_cases h : ∃ y, x ∈ range (band g y)
  · obtain ⟨y, p, rfl⟩ := h
    rw [FundamentalGroup.DiscBands.push_apply (injective_band g) (disjoint_band g)]
    rcases y with j | j <;> simp only [band, Sum.elim_inl, Sum.elim_inr] at hx ⊢
    · exact fun hc => hx (bandV_mem_cores_iff.2 (bandV_mem_cores_iff (i := j.rev)
        (p := FundamentalGroup.DiscBands.pushSquare s p) |>.1 hc :))
    · exact bandH_notMem_cores _ _
  · rwa [FundamentalGroup.DiscBands.push_of_forall_notMem s fun i hi => h ⟨i, hi⟩]

/-- The end of the track of a point. -/
def trackEnd (x : ↥(carrier g)) : ↥(carrier g) :=
  ⟨DiscBands.push (band g) 1 x, push_mem_carrier g 1 x.2⟩

/-- **The track of a point** under the push. -/
def track (x : ↥(carrier g)) : Path x (trackEnd x) where
  toFun s := ⟨DiscBands.push (band g) s x, push_mem_carrier g s x.2⟩
  continuous_toFun := (continuous_push_left g x).subtype_mk _
  source' := Subtype.ext (FundamentalGroup.DiscBands.push_zero (injective_band g) (disjoint_band g) _)
  target' := rfl

/-- The track of a point of the disc does not move. -/
theorem track_apply_of_mem_disc {x : ↥(carrier g)} (hx : (x : ℂ × ℝ) ∈ range disc)
    (s : unitInterval) : track x s = x :=
  Subtype.ext (FundamentalGroup.DiscBands.push_of_mem (injective_band g) (disjoint_band g)
    (band_inter_disc g) s hx)

namespace IsBandValue

variable {V : ∀ a b : ↥(carrier g), Path a b → FreeGroup (Fin g ⊕ Fin g)}

/-- The potential of a point. -/
def potential (V : ∀ a b : ↥(carrier g), Path a b → FreeGroup (Fin g ⊕ Fin g))
    (x : ↥(carrier g)) : FreeGroup (Fin g ⊕ Fin g) :=
  capWord g (trackEnd x : ℂ × ℝ).1 * (V _ _ (track x))⁻¹

/-- The potential of a point of the disc. -/
theorem potential_of_mem_disc (hV : IsBandValue V) {x : ↥(carrier g)}
    (hx : (x : ℂ × ℝ) ∈ range disc) : potential V x = capWord g (x : ℂ × ℝ).1 := by
  have he : trackEnd x = x := (track x).target.symm.trans (track_apply_of_mem_disc hx 1)
  have h1 : V _ _ (track x) = 1 :=
    hV.disc_eq _ fun t => (track_apply_of_mem_disc hx t).symm ▸ hx
  rw [potential, h1, inv_one, mul_one, he]

/-- A piece of a path off the cores in the disc with its bands cut. -/
theorem piece_cut (hV : IsBandValue V) {x y : ↥(carrier g)} (p : Path x y)
    (hU : ∀ t, (p t : ℂ × ℝ) ∉ cores g) (hc : ∀ t, (p t : ℂ × ℝ) ∈ DiscBands.cut (range disc) (band g)) :
    potential V x * V _ _ p * (potential V y)⁻¹ = 1 := by
  have hq := injective_band g
  have hd := disjoint_band g
  have hqC := band_inter_disc g
  have hcont : Continuous fun t : unitInterval =>
      DiscBands.push (band g) 1 (p t : ℂ × ℝ) :=
    (FundamentalGroup.DiscBands.continuous_push hq hd hqC (isCompact_range disc.continuous)).comp
      (continuous_const.prodMk ((continuous_subtype_val.comp p.continuous).subtype_mk hc) :
        Continuous fun t : unitInterval => ((1 : unitInterval),
          (⟨(p t : ℂ × ℝ), hc t⟩ : DiscBands.cut (range disc) (band g))))
  let p' : Path (trackEnd x) (trackEnd y) :=
    { toFun := fun t => trackEnd (p t)
      continuous_toFun := hcont.subtype_mk _
      source' := congrArg trackEnd p.source
      target' := congrArg trackEnd p.target }
  let s : Set ↥(carrier g) := Subtype.val ⁻¹' DiscBands.cut (range disc) (band g)
  have hsc : IsSimplyConnected s := by
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 (show DiscBands.cut (range disc) (band g) ⊆ carrier g from
        FundamentalGroup.DiscBands.cut_subset)]
    exact FundamentalGroup.DiscBands.isSimplyConnected_cut hq hd hqC
      (isCompact_range disc.continuous) isSimplyConnected_range_disc
  have htr : ∀ z : ↥(carrier g), (z : ℂ × ℝ) ∈ DiscBands.cut (range disc) (band g) →
      ∀ t, track z t ∈ s := fun z hz t =>
    FundamentalGroup.DiscBands.push_mem_cut hq hd hqC t hz
  have hp' : ∀ t, p' t ∈ s := fun t =>
    FundamentalGroup.DiscBands.push_mem_cut hq hd hqC 1 (hc t)
  have hx0 : (x : ℂ × ℝ) ∈ DiscBands.cut (range disc) (band g) := by simpa using hc 0
  have hy0 : (y : ℂ × ℝ) ∈ DiscBands.cut (range disc) (band g) := by simpa using hc 1
  have hhom : p.Homotopic ((track x).trans (p'.trans (track y).symm)) := by
    have hall : ∀ t, (track x).trans (p'.trans (track y).symm) t ∈ s := fun t => by
      have h : range ((track x).trans (p'.trans (track y).symm)) ⊆ s := by
        rw [Path.trans_range, Path.trans_range, Path.symm_range]
        rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩)
        exacts [htr x hx0 u, hp' u, htr y hy0 u]
      exact h ⟨t, rfl⟩
    have := hsc.simplyConnectedSpace
    exact Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => rfl)
      ((SimplyConnectedSpace.paths_homotopic (p.subtypeMk (s := s) hc)
        (((track x).trans (p'.trans (track y).symm)).subtypeMk hall)).map
          ⟨Subtype.val, continuous_subtype_val⟩)
  have hT : capWord g (trackEnd x : ℂ × ℝ).1 = capWord g (trackEnd y : ℂ × ℝ).1 := by
    have h := capWord_eq_of_path (g := g) (f := fun t => (p' t : ℂ × ℝ).1) (by fun_prop)
      fun t => by
        obtain ⟨w, hw⟩ := push_one_mem_disc g (p t).2
        have hu := push_notMem_cores g 1 (hU t)
        rw [← hw] at hu
        refine ⟨?_, ?_⟩
        · show ‖(DiscBands.push (band g) 1 (p t : ℂ × ℝ)).1‖ ≤ 1
          rw [← hw]
          exact mem_closedBall_zero_iff.1 w.2
        · show ((DiscBands.push (band g) 1 (p t : ℂ × ℝ)).1, (0 : ℝ)) ∉ cores g
          rw [← hw]
          exact hu
    simpa using h
  rw [hV.map_homotopic hhom, hV.map_trans, hV.map_trans, hV.map_symm,
    hV.disc_eq p' fun t => push_one_mem_disc g (p t).2, potential, potential, hT]
  group

/-- A piece of a path off the cores inside one band. -/
theorem piece_band (hV : IsBandValue V) {x y : ↥(carrier g)} (p : Path x y)
    (hU : ∀ t, (p t : ℂ × ℝ) ∉ cores g) (z : Fin g ⊕ Fin g)
    (hz : ∀ t, (p t : ℂ × ℝ) ∈ range (band g z)) :
    potential V x * V _ _ p * (potential V y)⁻¹ ∈ (sideHom g).range := by
  have hq := injective_band g
  have hd := disjoint_band g
  obtain ⟨a, ha⟩ : (x : ℂ × ℝ) ∈ range (band g z) := by simpa using hz 0
  obtain ⟨b, hb⟩ : (y : ℂ × ℝ) ∈ range (band g z) := by simpa using hz 1
  -- the track of the path in the square
  let a' := DiscBands.pushSquare 1 a
  let b' := DiscBands.pushSquare 1 b
  have hval : ∀ t, band g z (invFun (band g z) (p t : ℂ × ℝ)) = p t := fun t =>
    invFun_eq (hz t)
  let q : Path a b :=
    { toFun := fun t => invFun (band g z) (p t : ℂ × ℝ)
      continuous_toFun := (FundamentalGroup.DiscBands.continuousOn_invFun hq z).comp_continuous
        (continuous_subtype_val.comp p.continuous) hz
      source' := hq z (by rw [hval, p.source, ha])
      target' := hq z (by rw [hval, p.target, hb]) }
  have hsq : ∀ c : unitInterval × unitInterval,
      Continuous fun s => DiscBands.pushSquare s c := fun c => by
    refine continuous_const.prodMk (continuous_projIcc.comp ?_)
    unfold FundamentalGroup.DiscBands.pushHeight
    split_ifs <;> fun_prop
  let sq : ∀ c : unitInterval × unitInterval, Path c (DiscBands.pushSquare 1 c) := fun c =>
    ⟨⟨_, hsq c⟩, FundamentalGroup.DiscBands.pushSquare_zero c, rfl⟩
  have htr : ∀ (u : ↥(carrier g)) (c : unitInterval × unitInterval), band g z c = u →
      V _ _ (track u) = V _ _ ((sq c).map (bandIn g z).continuous) := fun u c h =>
    VanKampen.congr_of_forall_eq V _ _ fun t => Subtype.ext (by
      show DiscBands.push (band g) t (u : ℂ × ℝ) = band g z (DiscBands.pushSquare t c)
      rw [← h, FundamentalGroup.DiscBands.push_apply hq hd])
  have hp : V _ _ p = V _ _ (q.map (bandIn g z).continuous) :=
    VanKampen.congr_of_forall_eq V _ _ fun t => Subtype.ext (hval t).symm
  have hsum : (V _ _ (track x))⁻¹ * V _ _ p * V _ _ (track y) =
      (if a'.2 = 0 then 1 else (bandGen z)⁻¹) * (if b'.2 = 0 then 1 else bandGen z) := by
    rw [← hV.map_band z (((sq a).symm.trans q).trans (sq b))
      (FundamentalGroup.DiscBands.pushSquare_one_snd a)
      (FundamentalGroup.DiscBands.pushSquare_one_snd b), Path.map_trans, Path.map_trans,
      hV.map_trans, hV.map_trans]
    show _ = V _ _ ((sq a).map (bandIn g z).continuous).symm * _ * _
    rw [hV.map_symm, ← htr x a ha, ← htr y b hb, ← hp]
  have hend : ∀ (u : ↥(carrier g)) (c : unitInterval × unitInterval), band g z c = u →
      (trackEnd u : ℂ × ℝ) = band g z (DiscBands.pushSquare 1 c) := fun u c h => by
    show DiscBands.push (band g) 1 (u : ℂ × ℝ) = _
    rw [← h, FundamentalGroup.DiscBands.push_apply hq hd]
  have hre : potential V x * V _ _ p * (potential V y)⁻¹ =
      capWord g (band g z a').1 * ((V _ _ (track x))⁻¹ * V _ _ p * V _ _ (track y)) *
        (capWord g (band g z b').1)⁻¹ := by
    simp only [potential, hend x a ha, hend y b hb, a', b']
    group
  rw [hre, hsum]
  rcases z with j | j
  · -- a band `V`: both ends on one side of the core
    have hne : ∀ t, (q t).1 ≠ middle := fun t e => hU t (by
      rw [← hval t]
      exact bandV_mem_cores_iff.2 e)
    have hside := pos_iff_pos_of_ne_zero (f := fun t => (1 / 2 : ℝ) - (q t).1) (by fun_prop)
      (fun t e => hne t (Subtype.ext (show ((q t).1 : ℝ) = 1 / 2 from le_antisymm
          (sub_nonneg.1 e.ge) (sub_nonpos.1 e.le)))) 0 1
    simp only [q.source, q.target] at hside
    have hne0 : a.1 ≠ middle := by simpa using hne 0
    have hne1 : b.1 ≠ middle := by simpa using hne 1
    have hcase : ∀ c : unitInterval × unitInterval, c.1 ≠ middle → (c.2 = 0 ∨ c.2 = 1) →
        capWord g (band g (.inl j) c).1 = if (c.1 : ℝ) < 1 / 2 then genB j else 1 :=
      fun c hc ht => by
      obtain ⟨h1, h2, -⟩ := chordSide_bandV_self j.rev c.1 ht
      have hn : ‖(bandV g j.rev c).1‖ ≤ 1 := (Circle.norm_coe _).le
      split_ifs with hlt
      · exact (capWord_of_pos hn (h1 hlt)).trans (by rw [Fin.rev_rev])
      · refine capWord_of_neg fun i => ?_
        by_cases hi : j.rev = i
        · exact hi ▸ h2 (lt_of_le_of_ne (not_lt.1 hlt) fun e => hc (Subtype.ext e.symm))
        · exact chordSide_bandV_of_ne hi c.1 ht
    rw [hcase a' hne0 (FundamentalGroup.DiscBands.pushSquare_one_snd a),
      hcase b' hne1 (FundamentalGroup.DiscBands.pushSquare_one_snd b)]
    have hA : genA j ∈ (sideHom g).range := ⟨FreeGroup.of (sideA j), by simp⟩
    have hB : genB j * (genA j)⁻¹ * (genB j)⁻¹ ∈ (sideHom g).range :=
      ⟨FreeGroup.of (sideB j), by simp⟩
    have hiff : (a'.1 : ℝ) < 1 / 2 ↔ (b'.1 : ℝ) < 1 / 2 := by
      show (a.1 : ℝ) < 1 / 2 ↔ (b.1 : ℝ) < 1 / 2
      simpa [sub_pos] using hside
    by_cases hlt : (a'.1 : ℝ) < 1 / 2
    · rw [if_pos hlt, if_pos (hiff.1 hlt)]
      have hB' : genB j * genA j * (genB j)⁻¹ ∈ (sideHom g).range := by
        simpa [mul_assoc] using inv_mem hB
      split_ifs <;> simp only [bandGen, Sum.elim_inl, inv_inv, one_mul, mul_one,
        mul_inv_cancel, one_mem, hB, hB']
    · rw [if_neg hlt, if_neg fun h => hlt (hiff.2 h)]
      split_ifs <;> simp only [bandGen, Sum.elim_inl, inv_inv, one_mul, mul_one, inv_one,
        mul_inv_cancel, one_mem, inv_mem hA, hA]
  · -- a band `H`: from the outer region into its cap
    have hcase : ∀ c : unitInterval × unitInterval, (c.2 = 0 ∨ c.2 = 1) →
        capWord g (band g (.inr j) c).1 = if c.2 = 0 then 1 else genB j := by
      rintro ⟨s, t⟩ (rfl | rfl)
      · rw [if_pos rfl]
        exact capWord_of_neg fun i => chordSide_bandH_bottom i j.rev s
      · rw [if_neg one_ne_zero]
        refine (capWord_of_pos (le_of_eq ?_) (chordSide_bandH_top_self j.rev s)).trans
          (by rw [Fin.rev_rev])
        rw [bandH_top_fst, Circle.norm_coe]
    rw [hcase a' (FundamentalGroup.DiscBands.pushSquare_one_snd a),
      hcase b' (FundamentalGroup.DiscBands.pushSquare_one_snd b)]
    split_ifs <;> simp [bandGen]

/-- **The values of paths off the cores.** -/
theorem mem_range_sideHom (hV : IsBandValue V) {x y : ↥(carrier g)} (p : Path x y)
    (hU : ∀ t, (p t : ℂ × ℝ) ∉ cores g) :
    potential V x * V _ _ p * (potential V y)⁻¹ ∈ (sideHom g).range := by
  have hq := injective_band g
  have hd := disjoint_band g
  let O : Option (Fin g ⊕ Fin g) → Set unitInterval := fun o => (fun t => p t) ⁻¹'
    o.elim (Subtype.val ⁻¹' DiscBands.cut (range disc) (band g))
      fun z => Subtype.val ⁻¹' DiscBands.slab (band g) z (Ioo 0 1)
  have hO : ∀ o, IsOpen (O o) := by
    rintro (_ | z) <;> refine IsOpen.preimage p.continuous ?_
    · have h : (Subtype.val ⁻¹' DiscBands.cut (range disc) (band g) : Set ↥(carrier g)) =
          Subtype.val ⁻¹' (⋃ i, DiscBands.slab (band g) i {1 / 2})ᶜ := by
        ext u
        exact ⟨fun hu => hu.2, fun hu => ⟨u.2, hu⟩⟩
      exact h ▸ (isClosed_iUnion_of_finite fun i => FundamentalGroup.DiscBands.isClosed_slab i
        isClosed_singleton).isOpen_compl.preimage continuous_subtype_val
    · exact FundamentalGroup.DiscBands.isOpen_preimage_slab_Ioo hq hd (band_inter_disc g)
        (isCompact_range disc.continuous) z
  have hcov : univ ⊆ ⋃ o, O o := fun t _ => by
    by_cases h : (p t : ℂ × ℝ) ∈ DiscBands.cut (range disc) (band g)
    · exact mem_iUnion.2 ⟨none, h⟩
    · have h' : (p t : ℂ × ℝ) ∈ ⋃ i, DiscBands.slab (band g) i {1 / 2} := by
        by_contra h'
        exact h ⟨(p t).2, h'⟩
      obtain ⟨i, c, hc, hpc⟩ := mem_iUnion.1 h'
      refine mem_iUnion.2 ⟨some i, c, ?_, hpc⟩
      rw [mem_ofPred_eq, mem_singleton_iff.1 hc]
      norm_num
  obtain ⟨τ, h0, hmono, ⟨n, hn⟩, hτ⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hO hcov
  have key : ∀ k, potential V (p (τ 0)) * V _ _ (p.subpath (τ 0) (τ k)) *
      (potential V (p (τ k)))⁻¹ ∈ (sideHom g).range := by
    intro k
    induction k with
    | zero =>
      rw [hV.isCocycleOn.of_forall_eq_const (c := p (τ 0)) (mem_univ _) _ fun t => by simp]
      simp
    | succ k ih =>
      obtain ⟨o, ho⟩ := hτ k
      have hstep : potential V (p (τ k)) * V _ _ (p.subpath (τ k) (τ (k + 1))) *
          (potential V (p (τ (k + 1))))⁻¹ ∈ (sideHom g).range := by
        have hmem : ∀ t, p.subpath (τ k) (τ (k + 1)) t ∈ (fun u => p u) '' Icc (τ k) (τ (k + 1)) :=
          VanKampen.subpath_mem_of_le p (hmono k.le_succ) fun u hu => mem_image_of_mem _ hu
        have hoff : ∀ t, (p.subpath (τ k) (τ (k + 1)) t : ℂ × ℝ) ∉ cores g := fun t => by
          obtain ⟨u, -, hu⟩ := hmem t
          exact hu ▸ hU u
        rcases o with _ | z
        · rw [hV.piece_cut _ hoff fun t => by
            obtain ⟨u, hu, he⟩ := hmem t
            exact he ▸ ho hu]
          exact one_mem _
        · exact hV.piece_band _ hoff z fun t => by
            obtain ⟨u, hu, he⟩ := hmem t
            exact he ▸ image_subset_range _ _ (ho hu)
      rw [hV.isCocycleOn.subpath_mul p (hmono k.zero_le) (hmono k.le_succ) fun _ _ => mem_univ _]
      convert mul_mem ih hstep using 1
      group
  have := key n
  rw [h0, hn n le_rfl, VanKampen.congr_of_forall_eq V (p.subpath 0 1) p fun t => by
    rw [Path.subpath_zero_one]; rfl] at this
  simpa using this

end IsBandValue

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Bands
