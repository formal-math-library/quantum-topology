/-
Lifts on pieces of the source to nearby twisted curves.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.Lifts
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.Glue

/-!
# Lifts to twisted curves on pieces of the source

Lifts on two pieces that the limit curve tells apart by its two projections have, late, different
values.

## Main results

* `BorderedFloer.Isotopy.IsLift.eventually_ne`: different values.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric StripCover DiscBranchedCover EuclideanHalfSpace

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedSequence Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator} {O : Set ℂ}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {D : DeformationData v ι κ} {b : ℕ → D.Parameter}

/-- **Different values.** Lifts on pieces that the two projections of the curve tell apart have
late different values. -/
theorem IsLift.eventually_ne
    (hA : IsApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
    (hb : Tendsto b atTop (𝓝 0))
    {K K' : Set X} (hK : IsCompact K) (hK' : IsCompact K')
    {F F' : ∀ n, X → Xn n} (hF : IsLift Pm Pp u D b Pmn Ppn un vn K F)
    (hF' : IsLift Pm Pp u D b Pmn Ppn un vn K' F')
    (hsep : ∀ p ∈ K, ∀ p' ∈ K', completion v Pm Pp p = completion v Pm Pp p' → u p ≠ u p') :
    ∀ᶠ n in atTop, ∀ p ∈ K, ∀ p' ∈ K', F n p ≠ F' n p' := by
  have hloc : ∀ a ∈ K ×ˢ K', ∀ᶠ c : ℕ × X × X in atTop ×ˢ (𝓝[K] a.1 ×ˢ 𝓝[K'] a.2),
      F c.1 c.2.1 ≠ F' c.1 c.2.2 := by
    rintro ⟨p, p'⟩ ⟨hp, hp'⟩
    have h1 : Tendsto (fun c : ℕ × X × X => (c.1, c.2.1)) (atTop ×ˢ (𝓝[K] p ×ˢ 𝓝[K'] p'))
        (atTop ×ˢ 𝓝[K] p) := tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)
    have h2 : Tendsto (fun c : ℕ × X × X => (c.1, c.2.2)) (atTop ×ˢ (𝓝[K] p ×ˢ 𝓝[K'] p'))
        (atTop ×ˢ 𝓝[K'] p') := tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)
    have hmem := (tendsto_snd (f := (atTop : Filter ℕ))).eventually
      ((eventually_mem_nhdsWithin (s := K) (a := p)).prod_mk
        (eventually_mem_nhdsWithin (s := K') (a := p')))
    by_cases hf : completion v Pm Pp p = completion v Pm Pp p'
    · have hu : u p ≠ u p' := hsep p hp p' hp' hf
      filter_upwards [(((hF.tendsto p hp).comp h1).prodMk_nhds
        ((hF'.tendsto p' hp').comp h2)).eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
            (show (u p, u p') ∈ {a : H.Surface × H.Surface | a.1 ≠ a.2} from hu))] with c hc h
      exact hc (congrArg (un c.1) h)
    · have hlim := fun q : X => (hA.tendsto_completion D hb q).1
      filter_upwards [(((hlim p).comp (h1.mono_right
        (prod_mono_right _ nhdsWithin_le_nhds))).prodMk_nhds ((hlim p').comp (h2.mono_right
        (prod_mono_right _ nhdsWithin_le_nhds)))).eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
            (show (_, _) ∈ {a : ℂ × ℂ | a.1 ≠ a.2} from hf)),
        hmem, tendsto_fst.eventually (hF.lifts.and hF'.lifts)] with c hc hcm ⟨hc1, hc2⟩ h
      exact hc ((hc1.2.2 _ hcm.1).symm.trans ((congrArg _ h).trans (hc2.2.2 _ hcm.2)))
  refine ((hK.prod hK').induction_on (p := fun A => ∀ᶠ n in atTop, ∀ a ∈ A,
    a ∈ K ×ˢ K' → F n a.1 ≠ F' n a.2) (.of_forall fun n a ha => ha.elim)
    (fun A B hAB hB => hB.mono fun n hn a ha => hn a (hAB ha))
    (fun A B h h' => (h.and h').mono fun n hn a ha => ha.elim (hn.1 a) (hn.2 a))
    fun a ha => ?_).mono fun n hn p hp p' hp' => hn (p, p') ⟨hp, hp'⟩ ⟨hp, hp'⟩
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (hloc a ha)
  refine ⟨{c | pb c}, ?_, hpa.mono fun n hn c hc _ => hab hn hc⟩
  rwa [nhdsWithin_prod_eq]

end BorderedFloer.Isotopy
