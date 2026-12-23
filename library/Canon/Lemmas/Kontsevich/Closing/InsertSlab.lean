/-
The slabs of a closed string picture next to its window.
-/
import Canon.Lemmas.Kontsevich.Closing.InsertCaps
import Canon.Lemmas.Kontsevich.Plat.SlabConnection
import Canon.Lemmas.Kontsevich.Plat.WordModel

/-!
# The slabs of a closed string picture

Between the window and the caps the edges of a closed string picture follow the strands of the
plat data: the first edges and the returning edges above the window, the last edges and the
returning edges below it.  So the series of such a slab is the cabling of the holonomy of the
strands of the data.

* `Kontsevich.Closing.dataHol`: the holonomy of the strands of the data.
* `Kontsevich.Closing.wordSeries_slabCoeff`: the two slabs.
-/

open MeasureTheory Set Filter Topology KZAssociator ChordDiagram StrandChord

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Closing

open Invariance LinkInvariance Milnor Plat StrandChord.Plat StrandChord.ClosedPlat

variable {m : ℕ}

/-- The strands of a family of plat data, as a family of pictures between the heights `±1`. -/
def dataStrands (F : DatumFamily m) : PictureFamily :=
  ⟨2 * m, fun _ => true, fun _ _ => -1, fun _ _ => 1, fun e u => F.Z e u⟩

/-- The holonomy of the strands of the data from the height `b` to the height `a`, for the chords
scaled by `1 / (2 π i)`. -/
def dataHol (F : DatumFamily m) (u a b : ℝ) :
    GradedCompletion (ChordAlgebra.degreePart ℂ (Fin (2 * m))) :=
  wordSeries (fun q => kzScalar • chordLetter (2 * m) q)
    fun l => iterInt ((dataStrands F).pic u).form l a b

variable {M : StringPicture m} {h : ℝ} {π : Equiv.Perm (Fin m)} {p : Fin m → ℂ} {B : ℝ}
  {F : DatumFamily m} {δ : ℝ → ℝ} {Λ : Set ℝ}

/-- The forms of smooth strands that do not meet are continuous. -/
theorem continuous_form_strands {u : ℝ} (hZ : ∀ j, ContDiff ℝ ∞ (F.Z j u))
    (hi : ∀ t, Function.Injective fun j => F.Z j u t) (q : Fin (2 * m) × Fin (2 * m)) :
    Continuous (((dataStrands F).pic u).form q) := by
  show Continuous fun t =>
    (deriv (F.Z q.1 u) t - deriv (F.Z q.2 u) t) / (F.Z q.1 u t - F.Z q.2 u t)
  by_cases hq : q.1 = q.2
  · simp only [hq, sub_self, zero_div]
    exact continuous_const
  · exact ((hZ q.1).continuous_deriv (by simp) |>.sub ((hZ q.2).continuous_deriv (by simp))).div
      ((hZ q.1).continuous.sub (hZ q.2).continuous) fun t h0 => hq (hi t (sub_eq_zero.1 h0))

/-- The strands of the data are smooth in the height. -/
theorem IsCarrier.contDiff_Z (hF : IsCarrier F π p B δ Λ) {u : ℝ} (hu : u ∈ Λ)
    (j : Fin (2 * m)) : ContDiff ℝ ∞ (F.Z j u) := by
  rw [← contDiffOn_univ]
  exact (hF.smooth_Z j).comp (contDiffOn_const.prodMk contDiffOn_id) fun t _ => ⟨hu, trivial⟩

/-- The sum over the ordered pairs of a symmetric function without diagonal is half the sum over
all pairs. -/
theorem two_smul_sum_lt {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (G : Fin N × Fin N → V) (hsymm : ∀ a b, G (b, a) = G (a, b)) (hdiag : ∀ a, G (a, a) = 0) :
    (2 : ℂ) • ∑ q, (if q.1 < q.2 then G q else 0) = ∑ q, G q := by
  have h1 : ∑ q, (if q.1 < q.2 then G q else 0) = ∑ q, (if q.2 < q.1 then G q else 0) := by
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun q => ?_
    obtain ⟨a, b⟩ := q
    show (if a < b then G (a, b) else 0) = if a < b then G (b, a) else 0
    rw [hsymm]
  rw [two_smul]
  conv_lhs => arg 2; rw [h1]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨a, b⟩ := q
  rcases lt_trichotomy a b with hab | rfl | hab
  · simp [hab, hab.not_gt]
  · simp [hdiag]
  · simp [hab, hab.not_gt]

/-- The connection of strands cabled to some of the edges of a bigger picture. -/
theorem sum_smul_pullLetter_chordLetter {N N' : ℕ} (f : Fin N' → Option (Fin N))
    (e : Fin N → Fin N') (he : ∀ x a, f x = some a ↔ e a = x) (c : ℂ) (G : Fin N × Fin N → ℂ)
    (hsymm : ∀ a b, G (b, a) = G (a, b)) (hdiag : ∀ a, G (a, a) = 0)
    (G' : Fin N' × Fin N' → ℂ) (hG : ∀ a b, G' (e a, e b) = G (a, b))
    (hG0 : ∀ x y, f x = none ∨ f y = none → G' (x, y) = 0) :
    ∑ q, G' q • (c • chordLetter N' q) =
      ∑ q, G q • pullLetter f (fun q => c • chordLetter N q) q := by
  have hinj : Function.Injective e := fun a b hab =>
    Option.some_injective _ (((he _ a).2 rfl).symm.trans ((he _ b).2 hab.symm))
  have hcases : ∀ x, f x = none ∨ ∃ a, e a = x := fun x => by
    rcases hx : f x with _ | a
    · exact Or.inl rfl
    · exact Or.inr ⟨a, (he x a).1 hx⟩
  have hsymm' : ∀ x y, G' (y, x) = G' (x, y) := by
    intro x y
    rcases hcases x with hx | ⟨a, rfl⟩
    · rw [hG0 x y (Or.inl hx), hG0 y x (Or.inr hx)]
    rcases hcases y with hy | ⟨b, rfl⟩
    · rw [hG0 _ y (Or.inr hy), hG0 y _ (Or.inl hy)]
    · rw [hG, hG, hsymm]
  have hdiag' : ∀ x, G' (x, x) = 0 := fun x => by
    rcases hcases x with hx | ⟨a, rfl⟩
    · exact hG0 x x (Or.inl hx)
    · rw [hG, hdiag]
  refine Subtype.ext ?_
  refine smul_right_injective _ (two_ne_zero (α := ℂ)) ?_
  simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, pullLetter]
  have hchord : ∀ a b : Fin N, a ≠ b →
      ChordAlgebra.pull ℂ f (ChordAlgebra.of ℂ (Fin N) (Diagram.chord a b)) =
        ChordAlgebra.of ℂ (Fin N') (Diagram.chord (e a) (e b)) := by
    intro a b hab
    have hfil : ∀ a, Finset.univ.filter (fun x => f x = some a) = {e a} := fun a => by
      ext x
      simp [he, eq_comm]
    rw [ChordAlgebra.pull_of_chord ℂ f hab, hfil, hfil, Finset.sum_singleton, Finset.sum_singleton]
  have hl : ∀ (n : ℕ) (K : Fin n × Fin n → ℂ) (q : Fin n × Fin n),
      K q • c • ((chordLetter n q : ChordAlgebra.degreePart ℂ (Fin n) 1) : ChordAlgebra ℂ (Fin n)) =
        if q.1 < q.2 then (K q * c) • ChordAlgebra.of ℂ (Fin n) (Diagram.chord q.1 q.2) else 0 := by
    intro n K q
    unfold chordLetter
    split_ifs with hq
    · rw [ChordAlgebra.coe_chordPart, one_smul, smul_smul]
    · rw [Submodule.coe_zero, smul_zero, smul_zero]
  have hr : ∀ q : Fin N × Fin N,
      G q • ChordAlgebra.pull ℂ f
          (c • ((chordLetter N q : ChordAlgebra.degreePart ℂ (Fin N) 1) : ChordAlgebra ℂ (Fin N))) =
        if q.1 < q.2 then (G q * c) • ChordAlgebra.of ℂ (Fin N') (Diagram.chord (e q.1) (e q.2))
        else 0 := by
    intro q
    unfold chordLetter
    split_ifs with hq
    · rw [ChordAlgebra.coe_chordPart, one_smul, map_smul, hchord _ _ hq.ne, smul_smul]
    · rw [Submodule.coe_zero, smul_zero, map_zero, smul_zero]
  show (2 : ℂ) • _ = (2 : ℂ) • _
  simp only [hl, hr]
  rw [two_smul_sum_lt (fun q : Fin N' × Fin N' =>
      (G' q * c) • ChordAlgebra.of ℂ (Fin N') (Diagram.chord q.1 q.2))
      (fun x y => by
        by_cases hxy : x = y
        · rw [hxy]
        · rw [hsymm', Diagram.chord_comm hxy])
      (fun x => by rw [hdiag', zero_mul, zero_smul]),
    two_smul_sum_lt (fun q : Fin N × Fin N =>
      (G q * c) • ChordAlgebra.of ℂ (Fin N') (Diagram.chord (e q.1) (e q.2)))
      (fun a b => by
        by_cases hab : a = b
        · rw [hab]
        · rw [hsymm, Diagram.chord_comm (hinj.ne hab)])
      (fun a => by rw [hdiag, zero_mul, zero_smul])]
  refine (Fintype.sum_of_injective (Prod.map e e) (hinj.prodMap hinj) _ _ (fun q hq => ?_)
    fun q => by rw [Prod.map_fst, Prod.map_snd, ← hG]; rfl).symm
  obtain ⟨x, y⟩ := q
  rcases hcases x with hx | ⟨a, rfl⟩
  · rw [hG0 x y (Or.inl hx), zero_mul, zero_smul]
  rcases hcases y with hy | ⟨b, rfl⟩
  · rw [hG0 _ y (Or.inr hy), zero_mul, zero_smul]
  · exact absurd ⟨(a, b), rfl⟩ hq

variable (hM : M.IsMorseLike h p) (hF : IsCarrier F π p B δ Λ)

include hF in
/-- **A slab of a closed string picture outside the window.**  If in a slab between the heights
`±1` outside the window exactly the edges at places of the plat live, the series of the slab is
the cabled holonomy of the strands of the data. -/
theorem wordSeries_slabCoeff {e : Fin m → Fin M.c} (he : ∀ i, M.strand (e i) = i) {u : ℝ}
    (hu : u ∈ Λ) {a b : ℝ} (hba : b ≤ a) (hb : -1 ≤ b) (ha : a ≤ 1)
    (hw : ∀ t ∈ Ioo b a, t ∉ Icc (-1 / 6 : ℝ) (1 / 6))
    (hal : ∀ t ∈ Ioo b a, ∀ x, ((insertFamily M h π F δ).pic u).Alive x t ↔
      ∃ c, edgePlace M.strand e π x = some c) :
    wordSeries (fun q => kzScalar • chordLetter (M.c + m) q) (slabCoeff M h π F δ u a b) =
      CompletedChordAlgebra.pull ℂ (edgePlace M.strand e π) (dataHol F u a b) := by
  classical
  have hD := hF.plat u hu
  set g : Fin (M.c + m) × Fin (M.c + m) → ℝ → ℂ := fun q t =>
    match edgePlace M.strand e π q.1, edgePlace M.strand e π q.2 with
    | some c, some c' => ((dataStrands F).pic u).form (c, c') t
    | _, _ => 0 with hg
  have hcont : ∀ q : Fin (2 * m) × Fin (2 * m), Continuous (((dataStrands F).pic u).form q) :=
    continuous_form_strands (hF.contDiff_Z hu) hD.injective
  have hgcont : ∀ q, Continuous (g q) := by
    intro q
    rcases h1 : edgePlace M.strand e π q.1 with _ | c <;>
      rcases h2 : edgePlace M.strand e π q.2 with _ | c' <;>
        simp only [hg, h1, h2] <;> first | exact continuous_const | exact hcont _
  have houter : ∀ x c, edgePlace M.strand e π x = some c → outerPlace M π x = c := by
    intro x c hx
    induction x using Fin.addCases with
    | left y =>
      simp only [edgePlace, Fin.addCases_left] at hx
      split_ifs at hx
      simp only [outerPlace, Fin.addCases_left]
      exact Option.some.inj hx
    | right i =>
      simp only [edgePlace, Fin.addCases_right] at hx
      simp only [outerPlace, Fin.addCases_right]
      exact Option.some.inj hx
  have hslab : slabCoeff M h π F δ u a b = fun l => iterInt g l a b := by
    funext l
    refine listIntegral_clip_eq_iterInt (M := ((insertFamily M h π F δ).pic u).toPicture)
      (fun q => (hgcont q).intervalIntegrable b a) (fun q t ht => ?_) l a ⟨hba, le_rfl⟩
    obtain ⟨x, y⟩ := q
    by_cases hxy : (∃ c, edgePlace M.strand e π x = some c) ∧
        ∃ c, edgePlace M.strand e π y = some c
    · obtain ⟨⟨c, hc⟩, ⟨c', hc'⟩⟩ := hxy
      rw [indicator_of_mem (show t ∈ {t | ((insertFamily M h π F δ).pic u).Alive x t ∧
        ((insertFamily M h π F δ).pic u).Alive y t} from
          ⟨(hal t ht x).2 ⟨c, hc⟩, (hal t ht y).2 ⟨c', hc'⟩⟩)]
      show g (x, y) t = ((insertFamily M h π F δ).pic u).form (x, y) t
      refine Eq.trans ?_ (form_insert_outer (hw t ht) x y).symm
      rw [houter x c hc, houter y c' hc']
      simp only [hg, hc, hc']
      have hev : ∀ j, (F.datum u).pos j =ᶠ[𝓝 t] F.Z j u := fun j => by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact (F.datum u).pos_of_abs_le hD j
          (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      show (deriv (F.Z c u) t - deriv (F.Z c' u) t) / (F.Z c u t - F.Z c' u t) =
        (deriv ((F.datum u).pos c) t - deriv ((F.datum u).pos c') t) /
          ((F.datum u).pos c t - (F.datum u).pos c' t)
      rw [(hev c).deriv_eq, (hev c').deriv_eq, (hev c).eq_of_nhds, (hev c').eq_of_nhds]
    · rw [indicator_of_notMem fun hA => hxy ⟨(hal t ht x).1 hA.1, (hal t ht y).1 hA.2⟩]
      rcases h1 : edgePlace M.strand e π x with _ | c
      · simp only [hg, h1]
      · rcases h2 : edgePlace M.strand e π y with _ | c'
        · simp only [hg, h1, h2]
        · exact absurd ⟨⟨c, h1⟩, ⟨c', h2⟩⟩ hxy
  rw [hslab, dataHol, pull_wordSeries]
  refine wordSeries_iterInt_congr _ _ isOpen_univ convex_univ (fun q => (hcont q).continuousOn)
    (fun q => (hgcont q).continuousOn) (fun t _ => ?_) trivial trivial
  refine sum_smul_pullLetter_chordLetter _ (placeEdge e π) (edgePlace_placeEdge he π) kzScalar
    (fun q => ((dataStrands F).pic u).form q t)
    (fun a b => Picture.form_swap ((dataStrands F).pic u) a b t)
    (fun a => ?_) _ (fun a b => ?_) fun x y hxy => ?_
  · show (_ - _) / (_ - _) = (0 : ℂ)
    rw [sub_self, sub_self, zero_div]
  · simp only [hg, (edgePlace_placeEdge he π _ _).2 rfl]
    rfl
  · rcases hxy with hx | hy
    · simp only [hg, hx]
    · rcases h1 : edgePlace M.strand e π x with _ | c <;> simp only [hg, h1, hy]

include hM hF in
/-- The edges that live between the window and the caps. -/
theorem alive_above_iff {first : Fin m → Fin M.c}
    (hfirst : ∀ x, M.IsFirst x ↔ first (M.strand x) = x) {u : ℝ} (hu : u ∈ Λ) {t : ℝ}
    (ht : t ∈ Ioo (1 / 6 : ℝ) 1) (x : Fin (M.c + m)) :
    ((insertFamily M h π F δ).pic u).Alive x t ↔
      ∃ c, edgePlace M.strand first π x = some c := by
  constructor
  · intro ha
    have hup := isUpper_of_alive hM hF hu ht.1.le ha
    induction x using Fin.addCases with
    | left y =>
      simp only [IsUpper, Fin.addCases_left] at hup
      exact ⟨_, by simp [edgePlace, (hfirst y).1 hup]; rfl⟩
    | right i => exact ⟨_, by simp [edgePlace]; rfl⟩
  · rintro ⟨c, hc⟩
    have hup : IsUpper M x := by
      induction x using Fin.addCases with
      | left y =>
        simp only [edgePlace, Fin.addCases_left] at hc
        split_ifs at hc with hy
        simpa [IsUpper] using (hfirst y).2 hy
      | right i => simp [IsUpper]
    refine ⟨?_, ?_⟩
    · show (insertFamily M h π F δ).lo x u < t
      induction x using Fin.addCases with
      | left y =>
        have hH := hF.two_le u hu (π (M.strand y))
        have h1 := (windowLevel_mem (lo_mem hM y)).2
        simp only [insertFamily, Fin.addCases_left]
        split_ifs <;> linarith [ht.1]
      | right i =>
        have hH := hF.two_le u hu (π i)
        simp only [insertFamily, Fin.addCases_right]
        linarith [ht.1]
    · show t < (insertFamily M h π F δ).hi x u
      rw [hi_of_isUpper u hup]
      linarith [ht.2, hF.two_le u hu (slot (outerPlace M π x))]

include hM hF in
/-- The edges that live between the cups and the window. -/
theorem alive_below_iff {last : Fin m → Fin M.c}
    (hlast : ∀ x, ¬ M.IsTip x ↔ last (M.strand x) = x) {u : ℝ} (hu : u ∈ Λ) {t : ℝ}
    (ht : t ∈ Ioo (-1) (-1 / 6 : ℝ)) (x : Fin (M.c + m)) :
    ((insertFamily M h π F δ).pic u).Alive x t ↔
      ∃ c, edgePlace M.strand last π x = some c := by
  constructor
  · intro ha
    have hlow := isLower_of_alive hM hF hu ht.2.le ha
    induction x using Fin.addCases with
    | left y =>
      simp only [IsLower, Fin.addCases_left] at hlow
      exact ⟨_, by simp [edgePlace, (hlast y).1 hlow]; rfl⟩
    | right i => exact ⟨_, by simp [edgePlace]; rfl⟩
  · rintro ⟨c, hc⟩
    have hlow : IsLower M x := by
      induction x using Fin.addCases with
      | left y =>
        simp only [edgePlace, Fin.addCases_left] at hc
        split_ifs at hc with hy
        simpa [IsLower] using (hlast y).2 hy
      | right i => simp [IsLower]
    refine ⟨?_, ?_⟩
    · show (insertFamily M h π F δ).lo x u < t
      rw [lo_of_isLower u hlow]
      linarith [ht.1, hF.two_le u hu (slot (outerPlace M π x))]
    · show t < (insertFamily M h π F δ).hi x u
      induction x using Fin.addCases with
      | left y =>
        have hH := hF.two_le u hu (π (M.strand y))
        have h1 := (windowLevel_mem (hi_mem hM y)).1
        simp only [insertFamily, Fin.addCases_left]
        split_ifs <;> linarith [ht.2]
      | right i =>
        have hH := hF.two_le u hu (π i)
        simp only [insertFamily, Fin.addCases_right]
        linarith [ht.2]

end Closing

end Kontsevich

end
