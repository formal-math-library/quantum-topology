import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.FurtherTheory.LeftTensored.LocallyCoCartesian
import Canon.Lemmas.InfinityCat.AssociatedValue
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.EquivalentValues

/-!
# Members of a full tensored part

An object over `[n]` of a tensored infinity-category is a family of `n` scalars with a last entry,
an object of the underlying infinity-category.  It lies in a full tensored part as soon as its
scalars and its last entry do.

## Main results

* `FurtherTheorems.IntegralTransforms.exists_app_eq_of_lastVertex`
* `FurtherTheorems.IntegralTransforms.exists_app_eq_of_isLinearFunctor`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace FurtherTheorems.IntegralTransforms

variable {A A' N N' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {p' : A' ⟶ NDelta.{u} 1} {i : A' ⟶ A}
  {s : N ⟶ A} {s' : N' ⟶ A'} {R : N' ⟶ N}

/-- **Membership in a full tensored part is read on the scalars and on the last entry.** -/
theorem exists_app_eq_of_lastVertex (hN' : IsLeftTensored p' s') (hN : IsLeftTensored p s)
    (hi : i ≫ p = p') (hR : R ≫ s = s' ≫ i)
    (hRc : ∀ e, IsCoCartesianEdge (s' ≫ p') e → IsCoCartesianEdge (s ≫ p) (R.app _ e))
    (hP : IsPushforwardClosed (s ≫ p) (Set.range (R.app (op ⦋0⦌))))
    {b : N _⦋0⦌} (hb : ∃ a, i.app _ a = s.app _ b) {n : ℕ} {e : N _⦋1⦌}
    (he : IsCoCartesianEdge (s ≫ p) e) (h₁ : N.δ 1 e = b)
    (hpe : (s ≫ p).app _ e = (NDelta.lastVertexEdge n).edge) (h₀ : ∃ c, R.app _ c = N.δ 0 e) :
    ∃ b', R.app _ b' = b := by
  have := quasicategory_nDelta_one.{u}
  have hq := hN.isCoCartesianFibration
  have := hq.1
  have : Quasicategory N := quasicategory_of_innerFibration (s ≫ p)
  obtain ⟨F, hF, hE⟩ := hN.segal n
  obtain ⟨F', hF', hE'⟩ := hN'.segal n
  obtain ⟨a, ha⟩ := hb
  obtain ⟨c, hc⟩ := h₀
  have hRp : R ≫ s ≫ p = s' ≫ p' := by rw [reassoc_of% hR, hi]
  have hbn : (s ≫ p).app _ b = NDelta.pt fun _ => ⦋n⦌ := by
    rw [← h₁]
    exact (δ_naturality_apply (s ≫ p) 1 e).trans
      ((congrArg _ hpe).trans (NDelta.lastVertexEdge n).src_eq)
  have hcn : (s ≫ p).app _ (N.δ 0 e) = NDelta.pt fun _ => ⦋0⦌ :=
    (δ_naturality_apply (s ≫ p) 0 e).trans
      ((congrArg _ hpe).trans (NDelta.lastVertexEdge n).tgt_eq)
  let Rf := fun v => fibreMap R hRp v
  let b₀ : (fibre (s ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) _⦋0⦌ :=
    ⟨b, (vertex_mem_fibre_iff _ _ _).2 hbn⟩
  let a₀ : (fibre p' (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) _⦋0⦌ :=
    ⟨a, (vertex_mem_fibre_iff _ _ _).2 (by
      rw [← hi]
      exact (congrArg (p.app _) ha).trans hbn)⟩
  let c₀ : (tensoredUnderlying p' s' : SSet.{u}) _⦋0⦌ := ⟨c, (vertex_mem_fibre_iff _ _ _).2 (by
    rw [← hRp]
    exact (congrArg ((s ≫ p).app _) hc).trans hcn)⟩
  obtain ⟨z, ⟨j⟩⟩ := exists_app_iso_of_isEquivalence hE' (a₀, c₀)
  have := hN.isDeltaMonoidal.isCoCartesianFibration.1
  have : Quasicategory (fibre p (NDelta.pt.{u} fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) :=
    quasicategory_fibre _ _
  have (m : ℕ) : Quasicategory (fibre (s ≫ p) (NDelta.pt.{u} fun _ : Fin 1 => ⦋m⦌) : SSet.{u}) :=
    quasicategory_fibre _ _
  -- the scalars and the last entry of the value at `z`
  have j₁ : hoObj ((fibreMap s rfl (NDelta.pt fun _ => ⦋n⦌)).app _ ((Rf _).app _ z)) ≅
      hoObj ((fibreMap s rfl (NDelta.pt fun _ => ⦋n⦌)).app _ b₀) := by
    have j' : hoObj ((fibreMap i hi _).app _ ((fibreMap s' rfl _).app _ z)) ≅
        hoObj ((fibreMap i hi _).app _ a₀) :=
      (hoFunctor.map (fst _ _ ≫ fibreMap i hi _)).toFunctor.mapIso j
    refine eqToIso (congrArg hoObj (Subtype.ext ?_)) ≪≫ j' ≪≫
      eqToIso (congrArg hoObj (Subtype.ext ha))
    exact congrArg (fun φ => φ.app _ z.1) hR
  have h₀ : AreNaturallyEquivalent (Rf _ ≫ F) (F' ≫ Rf _) :=
    hF'.areNaturallyEquivalent_fibreMap hq R hRp hRc hF
  obtain ⟨j₀⟩ := h₀.nonempty_hoObj_iso z
  have j₂ : hoObj (F.app _ ((Rf _).app _ z)) ≅ hoObj ((Rf _).app _ c₀) :=
    j₀ ≪≫ (hoFunctor.map (snd _ _ ≫ Rf _)).toFunctor.mapIso j
  obtain ⟨j₃⟩ := hF.nonempty_hoObj_iso hq b₀ he hpe h₁ (y := (Rf _).app _ c₀) hc.symm
  obtain ⟨k⟩ := nonempty_iso_pair j₁ (j₂ ≪≫ j₃.symm)
  obtain ⟨l⟩ := nonempty_iso_of_isEquivalence hE k
  exact mem_of_isPushforwardClosed hq.1 hP ((hoFunctor.map (fibre _ _).ι).toFunctor.mapIso l)
    ⟨z.1, rfl⟩

/-- **A linear functor with values in a full tensored part on underlying objects has values in it on
families.** -/
theorem exists_app_eq_of_isLinearFunctor {M : SSet.{u}} {r : M ⟶ A} {P : Set (M _⦋0⦌)}
    {H : M ⟶ N} (hN' : IsLeftTensored p' s') (hN : IsLeftTensored p s) (hi : i ≫ p = p')
    (hR : R ≫ s = s' ≫ i)
    (hRc : ∀ e, IsCoCartesianEdge (s' ≫ p') e → IsCoCartesianEdge (s ≫ p) (R.app _ e))
    (hQ : IsPushforwardClosed (s ≫ p) (Set.range (R.app (op ⦋0⦌))))
    (hr : IsCoCartesianFibration (r ≫ p)) (hP : IsPushforwardClosed (r ≫ p) P)
    (hPi : ∀ a ∈ P, ∃ a', i.app _ a' = r.app _ a) (hH : IsLinearFunctor p r s H)
    (hv : ∀ m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌, m.1 ∈ P →
      ∃ n, R.app _ n = (hH.underlying.app _ m).1) {a : M _⦋0⦌} (ha : a ∈ P) :
    ∃ n, R.app _ n = H.app _ a := by
  obtain ⟨n, hn⟩ := FurtherTheory.LeftTensored.exists_eq_pt ((r ≫ p).app _ a)
  obtain ⟨e, h₁, hpe, he⟩ := hr.2 a (NDelta.lastVertexEdge n).edge
    ((NDelta.lastVertexEdge n).src_eq.trans hn.symm)
  have hHp : H ≫ s ≫ p = r ≫ p := by rw [reassoc_of% hH.1]
  refine exists_app_eq_of_lastVertex hN' hN hi hR hRc hQ (e := H.app _ e) ?_ (hH.2 e he) ?_
    ((congrArg (fun φ => φ.app _ e) hHp).trans hpe) ?_
  · obtain ⟨a', ha'⟩ := hPi a ha
    exact ⟨a', ha'.trans (congrArg (fun φ => φ.app _ a) hH.1).symm⟩
  · exact (δ_naturality_apply H 1 e).symm.trans (congrArg _ h₁)
  · obtain ⟨n, hn⟩ := hv ⟨M.δ 0 e, (vertex_mem_fibre_iff _ _ _).2 ((δ_naturality_apply _ 0 e).trans
      ((congrArg _ hpe).trans (NDelta.lastVertexEdge n).tgt_eq))⟩ (hP e he (h₁ ▸ ha))
    exact ⟨n, hn.trans (δ_naturality_apply H 0 e)⟩

end FurtherTheorems.IntegralTransforms
