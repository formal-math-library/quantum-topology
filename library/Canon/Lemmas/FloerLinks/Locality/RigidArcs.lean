/-
Tangle maps of degree zero of arcs without crossings to themselves are told by the root value.
-/
import Canon.Lemmas.FloerLinks.ClassCyclic.Resolution
import Canon.Lemmas.FloerLinks.Locality.Rigid
import Canon.Lemmas.FloerLinks.Sweep.LoopScalar
import Canon.Lemmas.FloerLinks.Sweep.StepConnected
import Canon.Lemmas.FloerLinks.TangleMaps.Carried

/-!
# Rigidity of arcs

Arcs without crossings and loops take their pigments from the outside, so a tangle map of arcs to
themselves is diagonal on coloured resolutions.  In degree zero it is then one integer, since the
coloured resolutions are joined by steps, and the root value is that integer.

## Main results

* `FloerLinks.Locality.colours_eq_of_ranked`: arcs take their pigments from outside.
* `FloerLinks.Locality.eq_of_componentEntries_ne_zero`: maps in the disc are diagonal.
* `FloerLinks.Locality.isRigidAt_self_of_ranked`: **rigidity of arcs in degree zero**.
-/

open GlFoam GlFoam.FoamBetween FoamCat
open FloerLinks.RootValue FloerLinks.Monochrome FloerLinks.TangleMaps

noncomputable section

namespace FloerLinks.Locality

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {E E' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {d : ℤ} {Γ : PlaneWeb}

/-- A colouring passes a point that is no vertex. -/
theorem colour_eq_of_head_eq_tail {i k : Fin Γ.numEdges} (hv : ¬ Γ.IsVertex (Γ.tail i))
    {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ) (h : Γ.head k = Γ.tail i) :
    γ k = γ i := by
  have hdeg := Γ.degree (Γ.tail i) (Or.inl ⟨i, rfl⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdeg
  exact (hγ.eq_of_card_two (PlaneWeb.mem_segmentsThrough.2 (Or.inr h)) (hdeg.resolve_right hv) i
    (PlaneWeb.mem_segmentsThrough.2 (Or.inl rfl))).symm

/-- **Arcs take their pigments from outside**: colourings that agree outside are one. -/
theorem colours_eq_of_ranked (hΓ : ∀ p ∈ U, ¬ Γ.IsVertex p) (hr : IsRankedInside U Γ)
    {γ γ' : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ) (hγ' : Γ.IsColouring γ')
    (ho : SameOuterColours U γ γ') : γ = γ' := by
  refine funext fun i => ?_
  refine hr.induction (P := fun i => γ i = γ' i) (fun i hi => ho i i hi rfl rfl)
    (fun i ih => ?_) i
  by_cases hi : LeavesDisc U Γ i
  · exact ho i i hi rfl rfl
  rw [LeavesDisc, not_or, not_not, not_not] at hi
  obtain ⟨k, hk⟩ := exists_head_eq_tail i
  rw [← colour_eq_of_head_eq_tail (hΓ _ hi.1) hγ hk,
    ← colour_eq_of_head_eq_tail (hΓ _ hi.1) hγ' hk]
  exact ih k hk

open Classical in
/-- The entries of a component are those of the matrix of its list. -/
theorem mapEntries_eq_listMatrix {r : E.State} {r' : E'.State} {L : List (LocalTerm N)}
    {φ : StateSpace N ℤ (E.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (E'.resolution r')}
    {W : Fin L.length → FoamBetween (E.resolution r) (E'.resolution r')}
    (h : ∀ v, stateVector N E' r' (φ v) =
      Matrix.vecMul (stateVector N E r v) (listMatrix L W)) :
    Sweep.mapEntries φ = fun γ γ' => listMatrix L W γ.1 γ'.1 :=
  Sweep.mapEntries_eq fun v γ' => by
    rw [h, Matrix.vecMul, dotProduct,
      ← Finset.sum_subset (Finset.subset_univ ((E.resolution r).colourings N)) fun γ _ hγ => ?_]
    · exact (Finset.sum_coe_sort ((E.resolution r).colourings N)
        fun γ => stateVector N E r v γ * listMatrix L W γ γ'.1).symm
    · rw [eq_zero_of_mem_colourLattice (stateVector_mem v) fun q =>
        hγ (Finset.mem_filter.2 ⟨Finset.mem_univ _, q⟩), zero_mul]

open Classical in
/-- A map made of pieces in a disc over arcs without crossings is diagonal. -/
theorem eq_of_componentEntries_ne_zero (hE : AgreeOutside E E U m) (hz : E.numCrossings = m)
    (hr : ∀ r, IsRankedInside U (E.resolution r)) {f : GradedChainMap N E E d}
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} (hf : IsLocalMapWith U m tf f)
    {x y : Sweep.Coloured N E} (h : Sweep.componentEntries f x y ≠ 0) : x = y := by
  obtain ⟨hU, hUc, hne, -, -, hEf, -⟩ := hE
  obtain ⟨s, γ⟩ := x
  obtain ⟨s', γ'⟩ := y
  by_cases ho : SameOuter E E m s s'
  swap
  · exact absurd ((hf s s').1 ho) (Sweep.component_ne_zero h)
  obtain rfl : s = s' := funext fun c => Fin.ext (ho c c rfl (hz ▸ c.2))
  obtain ⟨W, hW, hfW⟩ := exists_realisations hz hz hf ho
  rw [Sweep.componentEntries, mapEntries_eq_listMatrix hfW] at h
  obtain ⟨hγ, hγ', hout⟩ := colours_of_listMatrix_ne_zero hU hUc.isClosed hW h
  exact congrArg _ (Subtype.ext
    (colours_eq_of_ranked (not_isVertex_resolution hU hne hEf hz s) (hr s) hγ hγ' hout))

/-- **Arcs without crossings are rigid to themselves in degree zero.** -/
theorem isRigidAt_self_of_ranked (hN : 0 < N) (hE : AgreeOutside E E U m)
    (hz : E.numCrossings = m) (hr : ∀ r, IsRankedInside U (E.resolution r)) (hd : d = 0) :
    IsRigidAt N E E U m d := by
  subst hd
  have key : ∀ {f : GradedChainMap N E E 0}, IsTangleMap U m f → ∃ z : ℤ,
      (∀ i, f.toFun i = z • LinearMap.id) ∧
        ∀ a, monochromeValue hE.2.2.2.1 a (f.toFun 0) = z := by
    intro f hf
    obtain ⟨-, tf, hf', -⟩ := hf
    exact Sweep.exists_toFun_eq_zsmul hE.2.2.2.1
      (fun x y h => eq_of_componentEntries_ne_zero hE hz hr hf' h)
      (ClassCyclic.isClassCyclic_resolution E N) (ClassCyclic.hasConnectedClasses_resolution E N)
      (Sweep.isStepConnected hE.2.2.2.1)
  intro p f g hf hg hfp hgp
  obtain ⟨u, hu, hu'⟩ := key hf
  obtain ⟨v, hv, hv'⟩ := key hg
  have huv : u = v := by
    have e := (hfp hE.2.2.2.1 ⟨0, hN⟩).trans (hgp hE.2.2.2.1 ⟨0, hN⟩).symm
    rw [hu', hv'] at e
    exact_mod_cast e
  exact FoamKom.isHomotopic_of_eq rfl fun i => by rw [hu, hv, huv]

end FloerLinks.Locality

end
