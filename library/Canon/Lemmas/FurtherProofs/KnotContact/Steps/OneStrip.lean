/-
The number of strips between two chords that are born together.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldRegular
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.NearDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.Strip
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.StripLimits

/-!
# One strip at a fold

## Main results

* `KnotContact.LineFamily.IsFold.eventually_strip`: for structures near one for which the
  coordinates are holomorphic there is exactly one strip from the longer chord at a fold to the
  shorter one.
-/

open Set Filter Topology UpperHalfPlane
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {p : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase} {R : ℝ}
  {x y : LinkChord K p}

/-- The discs with the ends of a strip are the strips between its chords. -/
theorem LinkDisc.IsStrip.hasSameEnds_iff {D : LinkDisc K p J₀} (hD : D.IsStrip x y)
    {E : LinkDisc K p J₁} : E.HasSameEnds D ↔ E.IsStrip x y := by
  obtain ⟨h1, h2, h3⟩ := hD
  refine ⟨fun ⟨h4, h5, h6⟩ => ⟨h4.trans h1, h5.trans h2, fun i => ?_⟩,
    fun ⟨h4, h5, h6⟩ => ⟨h4.trans h1.symm, h5.trans h2.symm, fun i => ?_⟩⟩
  · exact ⟨(h6 i).1.trans (h3 _).1, (h6 i).2.trans (h3 _).2⟩
  · exact ⟨(h6 i).1.trans (h3 _).1.symm, (h6 i).2.trans (h3 _).2.symm⟩

namespace LineFamily

open Gluing

variable {J : ℕ → Phase → Phase →L[ℝ] Phase} {F : LineFamily} {r b ϱ a ε : ℝ} {h : ℝ → ℝ}
  {O : Set Phase}

/-- **One strip at a fold.**  Let the structures `J m` converge to one for which the coordinates
near a pair of chords are holomorphic.  For large `m` there is a strip from the longer chord to the
shorter one, and up to the symmetries only one of them stays near the chords. -/
theorem IsFold.eventually_strip (hF : F.IsFold (conormalCone K ∪ fibreCone p) r b ϱ a ε h)
    (ha : 0 < a) (hnd : HasMorseLinkChords K p) (hJ₀ : IsAdmissible J₀)
    (hs : F.IsSplit J₀ r b) (hJ : ∀ m, IsAdmissible (J m)) (hlim : StructureTendsto R J J₀)
    (hx : x.start = F.point (a, 0) 0 1 ∧ x.length = h a)
    (hy : y.start = F.point (-a, 0) 0 1 ∧ y.length = h (-a)) (hO : O ⊆ F.region r b)
    (hclosed : ∀ z ∈ closure O, z.2 ≠ 0 → z ∈ O)
    (hcone : ∀ z ∈ O, ∀ c : ℝ, 0 < c → scaleFibre c z ∈ O) :
    x.degree = y.degree + 1 ∧ ∀ᶠ m in atTop, (∃ D : LinkDisc K p (J m), D.IsStrip x y) ∧
      ∀ D D' : LinkDisc K p (J m), D.IsStrip x y → D'.IsStrip x y →
        (∀ z ∈ puncturedHalf D.puncture, D.toFun z ∈ O) →
        (∀ z ∈ puncturedHalf D'.puncture, D'.toFun z ∈ O) →
          HalfMap.IsMoved (Units.posSubgroup ℝ) D.isDisc.halfMap D'.isDisc.halfMap := by
  obtain ⟨u, hu, hul⟩ := hF.exists_isDisc ha hJ₀.1 hs
  have hu' : IsDisc (conormalCone K ∪ fibreCone p) J₀ (fun _ : Fin 1 => 0) u (x.cylinder false)
      fun _ => y.cylinder false := by
    rw [← hx.1, ← hx.2, ← hy.1, ← hy.2] at hu
    exact hu
  have hdeg := hF.degree_eq ha hJ₀.1 hs hnd hu' hul
  refine ⟨hdeg, ?_⟩
  -- the strip for the limit
  let D₀ : LinkDisc K p J₀ := ⟨1, fun _ => 0, Subsingleton.strictMono _, fun _ => false, u, x,
    fun _ => y, .inl fun _ => rfl, hu'.contDiffOn, hu'.fibre_ne_zero, hu'.holomorphic,
      hu'.boundary, hu'.asymptotic_top, hu'.asymptotic, hJ₀.1⟩
  have hD₀ : D₀.IsStrip x y := ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  have hdim : D₀.dimension = 1 := by simp [LinkDisc.dimension, D₀, hdeg]
  have hreg : D₀.IsRegular := (hF.isRegular ha hnd.notMem hJ₀.1 hs hu' hul).1
  refine ((hreg.eventually_exists hnd hJ₀ hJ hlim univ_mem).mono fun m ⟨D, hD, _⟩ =>
    ⟨D, hD₀.hasSameEnds_iff.1 hD⟩).and ?_
  -- there is one only
  obtain ⟨R', hR'0, hRL, hstd₀, hstd, h𝒯, hS⟩ := hlim.exists_isSetting hJ₀ hJ hnd
  have hT₀ : (⟨J₀, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J₀ :=
    ⟨eqOn_refl _ _, eqOn_refl _ _⟩
  have hT (n : ℕ) : (⟨J n, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets (J n) :=
    ⟨eqOn_refl _ _, eqOn_refl _ _⟩
  by_contra hcon
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  push Not at h1
  choose D D' hD hD' hDO hDO' hmoved using h1
  have hur : ∀ z ∈ upperHalf, z ≠ 0 → u z ∈ F.region r b := fun z hz hz0 => by
    obtain ⟨z', hz', t, ht, h2⟩ := hul z hz hz0
    exact ⟨_, hF.lensMap_mem_ball ha (log_mem_endStrip hz), z', hz', t, ht, h2⟩
  have key {θ : ℕ → ℕ} (hθ : StrictMono θ) {D : ∀ n, LinkDisc K p (J (θ n))}
      (hD : ∀ n, (D n).IsStrip x y)
      (hDO : ∀ n, ∀ z ∈ puncturedHalf (D n).puncture, (D n).toFun z ∈ O) :=
    hF.exists_tendsto ha hS (Chord.isNondegenerate_union hnd) hJ₀.1 hs hT₀ (Or.inl hT₀)
      (fun n => (hJ (θ n)).1) (hlim.comp hθ.tendsto_atTop) (fun n => hT (θ n))
      (fun n => Or.inr ⟨θ n, hT (θ n)⟩)
      (x := .ofLinkChord x) (y := .ofLinkChord y) hx hy hO hclosed hcone
      (v := fun n => (D n).isDisc.halfMap)
      (fun n => (hD₀.hasSameEnds_iff.2 (hD n)).halfMap_mem (hT _) hR'0 hRL (hstd _))
      (fun n z => hDO n z ⟨z.im_pos.le, fun i => ne_ofReal z _⟩) hu hur (U := hu.halfMap)
      fun _ => rfl
  obtain ⟨ψ, hψ, v₁, h2, h3, h4⟩ := key hφ hD hDO
  obtain ⟨χ, hχ, v₂, h5, h6, h7⟩ := key (hφ.comp hψ) (fun n => hD' (ψ n)) (fun n => hDO' (ψ n))
  choose E hE hEv using fun n => D₀.exists_hasSameEnds (hJ _).1 hnd (hT _) (h3 (χ n))
  choose E' hE' hEv' using fun n => D₀.exists_hasSameEnds (hJ _).1 hnd (hT _) (h6 n)
  obtain ⟨n, hn⟩ := (hreg.eventually_isMoved hdim hnd hJ₀ (fun n => hJ (φ (ψ (χ n))))
    (hlim.comp ((hφ.comp hψ).comp hχ).tendsto_atTop) hE hE'
    ((h4.comp hχ.tendsto_atTop).congr fun n => (hEv n).symm)
    (h7.congr fun n => (hEv' n).symm)).exists
  rw [hEv, hEv'] at hn
  have he := HalfMap.isMoved_equivalence (Units.posSubgroup ℝ)
  exact hmoved (ψ (χ n)) (he.trans (h2 (χ n)) (he.trans hn (he.symm (h5 n))))

end LineFamily

end KnotContact

end
