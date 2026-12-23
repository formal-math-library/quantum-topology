/-
The weighted rectangle inputs at one truncation from the small squares of rectangles.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.RectangleIndexEnds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEnergyMultiplicity
import Canon.Lemmas.FloerAnalysis.TRI.RectangleIndexFinite
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.Proofs.ClassParity
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.TRI.Proofs.RectangleEndsAssembly

/-!
# A family of rectangles for a truncation

For good paths and four regular families over triangles of an admissible diagram the plumbed
family, perturbed between a small and a large height, is regular at the classes of index at most
zero that wind at most `β` times about the basepoints.  So when rectangles of such classes and
bounded energy have little of it on small squares, the rigid rectangles up to `β` are finitely many
and the classes of index zero up to `β` have their ends, which are the inputs of the associativity
of weighted sums at the truncation `β` (Ozsváth and Szabó, §8.4.3 and Theorem 8.16).

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_weightedRectangleEnds`: the family.
-/

open Set Metric Filter Topology HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MultiAnalyticData

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}

/-- **A family for the truncation `β`.**  For good paths and four regular families the weighted
inputs of associativity at the truncation `β` hold for some family over the rectangles, whose
rigid rectangles are nowhere negative off the circles. -/
theorem exists_weightedRectangleEnds {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hadm : D.IsAdmissible) {J : Fin N → Fin N → D.PathOn}
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hgood : ∀ a b (h : a < b), Δ.IsGoodPath p a b h.ne (J a b))
    (hij : i < j) (hjl : j < l) (hlo : l < o) {K : Fin N → Fin N → Fin N → D.FamilyOn}
    (hK₁ : Δ.IsRegularFamily p J i j l (K i j l)) (hK₂ : Δ.IsRegularFamily p J i l o (K i l o))
    (hK₃ : Δ.IsRegularFamily p J j l o (K j l o)) (hK₄ : Δ.IsRegularFamily p J i j o (K i j o))
    [Subsingleton (Fin D.k)] (m : Fin D.k)
    (h₁ : MinusTriangle.LevelEnds (D.curve i) (D.curve j) (D.curve l) (D.w m) (J i j) (J j l)
      (J i l) (K i j l))
    (h₂ : MinusTriangle.LevelEnds (D.curve i) (D.curve l) (D.curve o) (D.w m) (J i l) (J l o)
      (J i o) (K i l o))
    (h₃ : MinusTriangle.LevelEnds (D.curve j) (D.curve l) (D.curve o) (D.w m) (J j l) (J l o)
      (J j o) (K j l o))
    (h₄ : MinusTriangle.LevelEnds (D.curve i) (D.curve j) (D.curve o) (D.w m) (J i j) (J j o)
      (J i o) (K i j o))
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    (β : ℕ) (hsq : Δ.HasSmallSquaresUpTo p J i j l o (K i j l) (K i l o) (K j l o) (K i j o) G e β)
      :
    ∃ Jr, Weighted.RectangleEnds (Weighted.truncValue β) (D.curve i) (D.curve j) (D.curve l)
        (D.curve o) (fun _ => D.w m) (J i j) (J j l) (J l o) (J i o) (K i j l) (K i l o) (K j l o)
        (K i j o) Jr ∧
      ∀ x y z v (t : Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
          x y z v),
        ∀ q ∉ ⋃ a, ⋃ c, range (D.curve a c), ∀ k, HasRectangleWinding q t.1.1 k → 0 ≤ k := by
  have hil := hij.trans hjl
  have hjo := hjl.trans hlo
  have hio := hil.trans hlo
  have hfred : ∀ (T : ℝ) a b c, a < b → b < c → HasTriangleFredholm (range ∘ D.curve a)
      (range ∘ D.curve b) (range ∘ D.curve c) Δ.marked Δ.nearDiagonal Δ.metric (J a b) (J b c)
      (J a c) T p :=
    fun T a b c hab hbc => Δ.hasTriangleFredholm hab.ne hbc.ne (hab.trans hbc).ne (hJ a b)
      (hJ b c) (hJ a c) hp hp' T
  have hindex : ∀ (T : ℝ) a b c, a < b → b < c → HasTriangleFredholmIndex (range ∘ D.curve a)
      (range ∘ D.curve b) (range ∘ D.curve c) Δ.marked Δ.nearDiagonal Δ.metric (J a b) (J b c)
      (J a c) T p :=
    fun T a b c hab hbc => Δ.hasTriangleFredholmIndex hab.ne hbc.ne (hab.trans hbc).ne (hJ a b)
      (hJ b c) (hJ a c) hp hp' T
  have hpos : ∀ a b, a < b → D.HasPositiveIndex a b (J a b) := fun a b h =>
    (hgood a b h).toIsRegularPath.hasPositiveIndex hp hp'
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨T, hT, g₁, g₂, g₃, g₄, J₀, σ, lo, hi, hlo0, -, hhi, hJ₀, hsmall, hlarge⟩ :=
    Δ.exists_plumbedFamily hJ hK₁.2 hK₂.2 hK₃.2 hK₄.2
  have hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] m) := fun m => by fin_cases m <;> exact hJ _ _
  have hcoef := Δ.hasRectangleCoefficients hij.ne hjl.ne hlo.ne ![J i j, J j l, J l o, J i o]
    ![fun _ => 0, fun _ => 0, σ, fun _ => 0]
  have hcoef' := Δ.hasRectangleCoefficients hjl.ne hlo.ne hio.ne'
    (turnedPaths ![J i j, J j l, J l o, J i o])
    (turnedShifts ![fun _ => 0, fun _ => 0, σ, fun _ => 0])
  obtain ⟨hVo, hdiag, -, hg⟩ := Δ.data_conditions
  have hlarge₀ : ∀ S > hi / 2, ∀ z, (2 * S, z) ∈ rectangleDomain →
      J₀ (2 * S, z) = rectangleFamily S (K i j l) (K i l o) z := fun S hS z hz => by
    simpa using (hlarge (2 * S) (by linarith)).2 z hz
  have hsmall₀ : ∀ h, 0 < h → h ≤ lo → ∀ z, (h, z) ∈ rectangleDomain →
      J₀ (h, z) = flippedFamily h (K j l o) (K i j o) z := fun h h0 hh => (hsmall h h0 hh).2.2
  obtain ⟨C₀, hC₀⟩ := exists_isTamedField_rectangleFamily (G := G) hdiag hg hJ₀ hP hVo (hJ i l)
    (hJ j o) (hJ i j) (hJ j l) (hJ l o) (hJ i o) g₁ g₂ g₃ g₄ hlo0 hhi
    (fun h h0 hh => ⟨(hsmall h h0 hh).1, (hsmall h h0 hh).2.2⟩) fun h hh => (hlarge h hh).2
  choose E₀ hE₀ using fun x y z v => Δ.exists_energy_bound_rectangleModuli_le hij.ne hjl.ne hlo.ne
    hio.ne hJ₀ hP G hadm hC₀ x y z v β
  obtain ⟨H, hH⟩ := Δ.exists_height_isRegularRectangle_of_index g₁ g₂ hlarge₀ hJ hpos G he hij
    hjl hlo hp hp' (hfred T i j l hij hjl) (hfred T i l o hil hlo) (hindex T i j l hij hjl)
    (hindex T i l o hil hlo) hK₁.1 hK₂.1 hJ₀ hcoef β
    (fun x y z v => ⟨E₀ x y z v, hE₀ x y z v⟩)
    fun x y z v q R hR hμ hq hh hbig E hE => hsq.growing T (hi / 2) J₀ g₁ g₂ hlarge₀ x y z v E q
      (fun n => ⟨R n, hq n, hR n, hμ n⟩) hh hbig hE
  obtain ⟨L, hL0, hL⟩ := Δ.exists_height_isRegularRectangle_turned_of_index g₃ g₄ hsmall₀ hJ hpos
    G he hij hjl hlo hlo0 hp hp' (hfred T j l o hjl hlo) (hfred T i j o hij hjo)
    (hindex T j l o hjl hlo) (hindex T i j o hij hjo) hK₃.1 hK₄.1 hJ₀ hcoef' β
    (fun x y z v => ⟨E₀ x y z v, hE₀ x y z v⟩)
    fun x y z v q R hR hμ hq hh hbig E hE => hsq.vanishing T lo J₀ g₃ g₄ hlo0 hsmall₀ x y z v E q
      (fun n => ⟨R n, hq n, hR n, hμ n⟩) hh (fun n => (hbig n).symm) hE
  set a := min lo L with hadef
  set b := max (max hi H) a + 1 with hbdef
  have ha : 0 < a := lt_min hlo0 hL0
  have hab : a < b := by linarith [le_max_right (max hi H) a]
  have hbH : H ≤ b := by linarith [le_max_left (max hi H) a, le_max_right hi H]
  have hbhi : hi ≤ b := by linarith [le_max_left (max hi H) a, le_max_left hi H]
  obtain ⟨J', hJ'⟩ := Δ.exists_perturbation_isRegularInFrames hij.ne hjl.ne hlo.ne hio.ne hil.ne
    hp hp' hjo.ne hP hJ₀ ha hab.le
  set Jr := extendFamily J₀ J'.1
  have hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ Jr :=
    isRectangleFamily_extendFamily hJ₀ ha J'
  obtain ⟨C, htame⟩ := exists_isTamedField_extendFamily (G := G) hg hdiag hVo hJ₀ hP (hJ i l)
    (hJ j o) g₁ g₂ g₃ g₄ hlo0 hhi (fun h h0 hh => ⟨(hsmall h h0 hh).1, (hsmall h h0 hh).2.2⟩)
    (fun h hh => (hlarge h hh).2) ha J'
  choose E hE using fun x y z v => Δ.exists_energy_bound_rectangleModuli_le hij.ne hjl.ne hlo.ne
    hio.ne hJr hP G hadm htame x y z v β
  -- below `a`, in the band and from `b` on
  have hall : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (R : D.RectClass x y z v),
      (∀ m r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) → ∀ μ, μ ≤ 0 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      ∀ q ∈ rectangleModuli Jr R, (q.1 ∈ Ioo a b ∨ μ = 0) ∧
        ((1 / 5 ≤ q.1 ∧
            IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p Jr q) ∨
          IsRegularRectangle (D.curve j) (D.curve l) (D.curve o) (D.curve i) p (turnedFamily Jr)
            (turnPair q)) := by
    intro x y z v R hR μ hμ hi' q hq
    have hq0 : 0 < q.1 := hq.1
    by_cases hm : q.1 ∈ Ioo a b
    · exact ⟨Or.inl hm,
        (hJ' q x.1 y.1 z.1 v.1 hm (isSmoothRectangle_of_mem hq)).regular_or_turned hq0⟩
    have hq₀ := (mem_rectangleModuli_extendFamily_iff J' hm).1 hq
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hm
    rcases hm with hle | hge
    · obtain ⟨h0, hr⟩ := hL x y z v R hR μ hμ hi' q hq₀ (hle.trans (min_le_right _ _))
      exact ⟨Or.inr h0, Or.inr (hr.extendFamily_turned_of_le hp hp' hJ₀ ha hcoef' J' hq0 hle)⟩
    · obtain ⟨h0, hr⟩ := hH x y z v R hR μ hμ hi' q hq₀ (hbH.trans hge)
      exact ⟨Or.inr h0, Or.inl ⟨by linarith, hr.extendFamily_of_le hp hp' hJ₀ ha hcoef J' hge⟩⟩
  have hreg : D.HasRegularRectanglesUpTo p i j l o Jr β := fun x y z v R hR μ hμ hi' q hq =>
    (hall x y z v R hR μ hμ hi' q hq).2
  have hwm : ∀ {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
      {v : D.Generator i o} {R : D.RectClass x y z v},
      (∀ r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) →
      ∀ m' r, HasRectangleWinding (D.w m') R r → r ≤ (β : ℤ) := fun h m' r hr =>
    h r (Subsingleton.elim m' m ▸ hr)
  have hband : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (R : D.RectClass x y z v),
      (∀ m r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) → ∀ μ, μ ≤ -1 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      ∀ q ∈ rectangleModuli Jr R, q.1 ∈ Ioo a b := fun x y z v R hR μ hμ hi' q hq =>
    (hall x y z v R hR μ (by omega) hi' q hq).1.resolve_right (by omega)
  have hlargeR : ∀ S > b / 2, ∀ z, (2 * S, z) ∈ rectangleDomain →
      Jr (2 * S, z) = rectangleFamily S (K i j l) (K i l o) z := fun S hS z hz => by
    rw [show Jr (2 * S, z) = J₀ (2 * S, z) from
      extendFamily_eq_of_height J' (fun hm => by linarith [hm.2]) z]
    exact hlarge₀ S (by linarith) z hz
  have hsmallR : ∀ h, 0 < h → h ≤ a → ∀ z, (h, z) ∈ rectangleDomain →
      Jr (h, z) = flippedFamily h (K j l o) (K i j o) z := fun h h0 hh z hz => by
    rw [show Jr (h, z) = J₀ (h, z) from
      extendFamily_eq_of_height J' (fun hm => by linarith [hm.1]) z]
    exact hsmall₀ h h0 (hh.trans (min_le_left _ _)) z hz
  have hdisc : ∀ c d (h : c < d) (r s : D.Generator c d) (φ : D.DiscClass r s),
      IsMaslovIndex (range ∘ D.curve c) (range ∘ D.curve d) φ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J c d) (torus (range ∘ D.curve c))
        (torus (range ∘ D.curve d)) r.1 s.1 φ,
      TR.IsRegularDisc p (J c d) (torus (range ∘ D.curve c)) (torus (range ∘ D.curve d)) r.1 s.1
        u := fun c d h r s φ hφ u hu => by
    have hne := D.exists_ne_of_index_one h.ne hφ hu
    obtain ⟨-, hW, -, hhol⟩ := id hu
    exact (hgood c d h).regular (hgood c d h).path r s u ⟨hW, hhol⟩ hne
  have hemb : IsEmbedding e := (he i j hij.ne).isClosedEmbedding.isEmbedding
  have hfin : ∀ x y z v,
      {t : Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v |
        ∀ r, HasRectangleWinding (D.w m) t.1.1 r → r ≤ (β : ℤ)}.Finite :=
    Δ.finite_rectangles_of_index hij hjl hlo hJr hJ G he
      (fun x y z v => ⟨E x y z v, hE x y z v⟩) hpos ha
      (fun x y z v R hR μ hμ hi' q hq => Ioo_subset_Icc_self (hband x y z v R hR μ hμ hi' q hq))
      (fun x y z v R q hR hq E' h₀ hE' hh₀ hh => hsq.converging σ Jr hJr hreg x y z v E' q h₀
        (fun n => ⟨R n, hq n, (hR n).1, (hR n).2⟩) hh hh₀ hE') hp hp' hreg m
  refine ⟨Jr, Δ.weightedRectangleEnds hJr hij hjl hlo hio m h₁ h₂ h₃ h₄ hfin (he := hemb)
    fun x y z v k hk hkb => ?_, fun x y z v t q hq k hk =>
      Δ.winding_nonneg_of_rectangle_member hJr hij.ne hjl.ne hlo.ne hio.ne t.2.2 hq hk⟩
  -- the ends of a class of index zero
  have hframes : ∀ {x' : D.Generator i j} {y' : D.Generator j l} {z' : D.Generator l o}
      {v' : D.Generator i o} (R : D.RectClass x' y' z' v'),
      (∀ m r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) →
      ∀ q ∈ rectangleModuli Jr R,
        IsRegularInFrames (D.curve i) (D.curve j) (D.curve l) (D.curve o) p Jr q :=
    fun R hR hRi q hq => hJ' q _ _ _ _ (hband _ _ _ _ R hR _ le_rfl hRi q hq)
      (isSmoothRectangle_of_mem hq)
  have off : ∀ {q : D.Surface}, q ∉ (⋃ e, familySet D.curve e) → ∀ e c,
      q ∉ (range ∘ D.curve e) c := fun hq e c => D.notMem_circle hq e c
  refine Δ.hasEndsOver_of_index hij hjl hlo hp hp' hJ hpos hJr G g₁ g₂ g₃ g₄ (lo := a)
    (TJ := b / 2) ha hlargeR hsmallR (hfred T) (hindex T) hK₁.1 hK₂.1 hK₃.1 hK₄.1 hreg he
    (hE x y z v) (fun q h₀ => hsq.converging σ Jr hJr hreg x y z v _ q h₀)
    (fun q => hsq.growing T (b / 2) Jr g₁ g₂ hlargeR x y z v _ q)
    (fun q => hsq.vanishing T a Jr g₃ g₄ ha hsmallR x y z v _ q) hk (hwm hkb)
    (fun x' φ R hφ hR hs u hu q hq => ?_) (fun y' φ R hφ hR hs u hu q hq => ?_)
    (fun z' φ R hφ hR hs u hu q hq => ?_) fun v' φ R hφ hR hs u hu q hq => ?_
  · have hb := Δ.winding_le_of_splice hij.ne (hJ i j) hu
      (fun t ht n r => hasRectangleWinding_spliceRectangleFirst (off ht i) (off ht j) (off ht l)
        (off ht o)) (hs.symm ▸ hwm hkb)
    subst hs
    exact Δ.isGluedEnd_first hemb hij.ne hjl.ne hlo.ne hio.ne hP hJr.moved hp hp' hil.ne hjo.ne
      (hframes R hb hR q hq) hR hq hφ hu (hdisc i j hij _ _ φ hφ u hu)
  · have hb := Δ.winding_le_of_splice hjl.ne (hJ j l) hu
      (fun t ht n r => hasRectangleWinding_spliceRectangleSecond (off ht i) (off ht j) (off ht l)
        (off ht o)) (hs.symm ▸ hwm hkb)
    subst hs
    exact Δ.isGluedEnd_second hemb hij.ne hjl.ne hlo.ne hio.ne hP hJr.moved hp hp' hil.ne hjo.ne
      (hframes R hb hR q hq) hR hq hφ hu (hdisc j l hjl _ _ φ hφ u hu)
  · have hb := Δ.winding_le_of_splice hlo.ne (hJ l o) hu
      (fun t ht n r => hasRectangleWinding_spliceRectangleThird (off ht i) (off ht j) (off ht l)
        (off ht o)) (hs.symm ▸ hwm hkb)
    subst hs
    exact Δ.isGluedEnd_third hemb hij.ne hjl.ne hlo.ne hio.ne hP hJr.moved hp hp' hil.ne hjo.ne
      (hframes R hb hR q hq) hR hq hφ hu (hdisc l o hlo _ _ φ hφ u hu)
  · have hb := Δ.winding_le_of_splice hio.ne (hJ i o) hu
      (fun t ht n r hn hr => add_comm n r ▸ hasRectangleWinding_spliceRectangleLast (off ht i)
        (off ht j) (off ht l) (off ht o) hr hn) (hs.symm ▸ hwm hkb)
    subst hs
    exact Δ.isGluedEnd_last hemb hij.ne hjl.ne hlo.ne hio.ne hP hJr.moved hp hp' hil.ne hjo.ne
      (hframes R hb hR q hq) hR hq hφ hu (hdisc i o hio _ _ φ hφ u hu)

end FurtherProofs.RationalSurgery.FloerAnalysis.MultiAnalyticData
