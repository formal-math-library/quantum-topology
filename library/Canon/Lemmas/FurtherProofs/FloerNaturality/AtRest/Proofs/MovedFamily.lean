/-
Regular choices from isotopies away from the circles.
-/
import Canon.FloerAnalysis.Naturality.SmallPerturbation
import Canon.Lemmas.FurtherTheory.FloerNaturality.Records.FamilyStructures
import Canon.Lemmas.FurtherTheory.FloerNaturality.SphereFree.Precomposition
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.FurtherNotions.JoinedChoices.Agreement
import Canon.Lemmas.FurtherProofs.FloerNaturality.AtRest.Proofs.MovedDiagram
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.SmoothFamily
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# Isotopies away from the circles lead through regular choices

When an isotopy of the surface of an embedded diagram is at rest near the points of all tuples
outside the open set of the data, the complex structures that it carries along have the same discs
for one path.  So they lead from the diagram to its end through regular choices.

## Main results

* `FurtherProofs.FloerNaturality.IsAtRest.agreeUpToStructure`: the diagrams agree.
* `FurtherProofs.FloerNaturality.IsAtRest.areJoinedByRegularChoices`: the ends are joined.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer FloerAnalysis SymmetricProductSpace FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {O : Set D.Surface}
  {e e' : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}

namespace IsAtRest

/-- Maps that agree with the identity on the points of a tuple fix it. -/
theorem map_eq_self {S : Type*} [TopologicalSpace S] {d : ℕ} {k : S → S}
    {x : SymmetricProductSpace S d} (hx : ∀ p ∈ points x, k p = p) : map k x = x :=
  (map_congr hx).trans (map_id' x)

/-- Two diffeomorphisms at rest on `O` differ by one at rest on `O`. -/
theorem trans_symm_apply (h : IsAtRest D O e) (h' : IsAtRest D O e') {p : D.Surface} (hp : p ∈ O) :
    e.trans e'.symm p = p ∧ e'.trans e.symm p = p := by
  refine ⟨?_, ?_⟩
  · show e'.symm (e p) = p
    rw [h.eqOn p hp]
    exact e'.toEquiv.symm_apply_eq.2 (h'.eqOn p hp).symm
  · show e.symm (e' p) = p
    rw [h'.eqOn p hp]
    exact e.toEquiv.symm_apply_eq.2 (h.eqOn p hp).symm

/-- **The diagrams agree up to the complex structure.** -/
theorem agreeUpToStructure (h : IsAtRest D O e) (h' : IsAtRest D O e') :
    AgreeUpToStructure h.diagram h'.diagram (e.trans e'.symm).toHomeomorph
      (map (e.trans e'.symm)) := by
  have hmap : ∀ p, e' (e.trans e'.symm p) = e p := fun p => e'.apply_symm_apply (e p)
  have hl : ∀ i, range ((D.inclusion ∘ e') ∘ D.lower i) = range ((D.inclusion ∘ e) ∘ D.lower i) :=
    fun i => congrArg range (funext fun t => congrArg D.inclusion
      ((h'.apply_lower i t).trans (h.apply_lower i t).symm))
  have hu : ∀ i, range ((D.inclusion ∘ e') ∘ D.upper i) = range ((D.inclusion ∘ e) ∘ D.upper i) :=
    fun i => congrArg range (funext fun t => congrArg D.inclusion
      ((h'.apply_upper i t).trans (h.apply_upper i t).symm))
  refine ⟨⟨rfl, image_id _, image_id _, funext fun p => congrArg D.inclusion (hmap p), ?_, ?_, ?_⟩,
    fun x => ?_, ?_, ?_, fun p v w => ?_⟩
  · exact congrArg range (funext fun i => (image_id _).trans (hl i).symm)
  · exact congrArg range (funext fun i => (image_id _).trans (hu i).symm)
  · exact e'.symm_apply_eq.2 (h.apply_basepoint.trans h'.apply_basepoint.symm)
  · obtain ⟨p, rfl⟩ := mk_surjective x
    exact ⟨p, Equiv.refl _, rfl, (map_mk _ _).symm⟩
  · ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact mem_of_eq_of_mem (s := D.marked) (hmap p) hp
    · intro hq
      refine ⟨e.symm (e' q), ?_, ?_⟩
      · exact mem_of_eq_of_mem (s := D.marked) (e.apply_symm_apply (e' q)) hq
      · show e'.symm (e (e.symm (e' q))) = q
        rw [e.apply_symm_apply, e'.symm_apply_apply]
  · ext x
    refine not_iff_not.1 ⟨fun hx => ?_, fun hx => ?_⟩
    · have h1 : map (e'.trans e.symm) (map (e.trans e'.symm) x) = x := by
        rw [map_map]
        refine map_eq_self fun p _ => ?_
        show e.symm (e' (e'.symm (e p))) = p
        rw [e'.apply_symm_apply, e.symm_apply_apply]
      rw [map_eq_self fun p hp => (h.trans_symm_apply h' (h.mem_of_notMem _ hx p hp)).2] at h1
      rwa [← h1]
    · show map (e.trans e'.symm) x ∉ D.nearDiagonal
      rwa [map_eq_self fun p hp => (h.trans_symm_apply h' (h.mem_of_notMem _ hx p hp)).1]
  · have key : ∀ (x' x : D.Surface) (_ : x' = x) (p q : ℂ),
        D.metric.inner x' p q = D.metric.inner x p q := by
      rintro x' _ rfl p q
      rfl
    have hc : ∀ v : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e' (e.trans e'.symm p)
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.trans e'.symm) p v)) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p v := fun v => by
      have h1 := mfderiv_comp p (e'.mdifferentiable (by simp) (e.trans e'.symm p))
        ((e.trans e'.symm).mdifferentiable (by simp) p)
      rw [show ⇑e' ∘ ⇑(e.trans e'.symm) = e from funext hmap] at h1
      exact (DFunLike.congr_fun h1 v).symm
    refine (h'.exists_metric.choose_spec.2 _ _ _).trans (Eq.trans ?_
      (h.exists_metric.choose_spec.2 p v w).symm)
    refine (key _ _ (hmap p) _ _).trans ?_
    exact congrArg₂ (fun a b : ℂ => D.metric.inner (e p) (Complex.I * a) b) (hc v) (hc w)

variable {s : X.SpinClass} {Φ : ℝ → D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}

/-- The complex structures carried along by an isotopy are a smooth family. -/
theorem isSurfaceFamily (h : ∀ t, IsAtRest D O (Φ t))
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × D.Surface => Φ p.1 p.2) :
    IsSurfaceFamily univ fun t => (Φ 0).trans (Φ t).symm := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × D.Surface => (Φ p.1).symm p.2 := fun p =>
    Manifold.contMDiffAt_symm_family hΦ BoundarylessManifold.isInteriorPoint
  refine (MarkedSurface.isSurfaceFamily_refl (S := D.Surface) (univ : Set ℝ)).precomp
    (ψ := fun t => (Φ 0).trans (Φ t).symm)
    (hs.comp (contMDiff_fst.prodMk ((Φ 0).contMDiff.comp contMDiff_snd))).contMDiffOn
    fun t _ p _ => ?_
  exact BP.det_mfderiv_comp_pos (f := Φ 0) (g := (Φ t).symm) ((Φ 0).mdifferentiable (by simp) p)
    ((Φ t).symm.mdifferentiable (by simp) _) ((h 0).det_pos p)
    (BP.det_mfderiv_symm_pos (Φ t) (h t).det_pos _)

/-- The diagram is admissible when `D` is. -/
theorem isAdmissibleFor {f : Flavour} (hadm : D.IsAdmissibleFor f s) (h : IsAtRest D O e) :
    h.diagram.IsAdmissibleFor f s := by
  have hw : h.diagram.inclusion h.diagram.basepoint = D.inclusion D.basepoint :=
    congrArg D.inclusion h.apply_basepoint
  have hl : (fun i => h.diagram.inclusion ∘ h.diagram.lower i) =
      fun i => D.inclusion ∘ D.lower i :=
    funext fun i => funext fun t => congrArg D.inclusion (h.apply_lower i t)
  have hu : (fun i => h.diagram.inclusion ∘ h.diagram.upper i) =
      fun i => D.inclusion ∘ D.upper i :=
    funext fun i => funext fun t => congrArg D.inclusion (h.apply_upper i t)
  unfold AnalyticDiagram.IsAdmissibleFor at hadm ⊢
  rwa [hw, hl, hu]

/-- The path, read along the isotopy, depends smoothly on the time. -/
theorem dependsSmoothly (h : ∀ t, IsAtRest D O (Φ t))
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × D.Surface => Φ p.1 p.2)
    {J : D.StructurePath}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J) :
    DependsSmoothly (E := Fin (D.genus + 1 - 1) → ℂ)
      (E' := fun _ : ℝ × ℝ => Fin (D.genus + 1 - 1) → ℂ) (Y := fun _ => D.SymProduct)
      (fun q => map ((Φ 0).trans (Φ q.1).symm)) (fun q => J q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ := by
  refine .of_forall (fun q _ z hz => ((isLocalDiffeomorphAt_map _ hz).mfderivToContinuousLinearEquiv
    (by simp)).injective) fun z₀ hz₀ => ?_
  by_cases hV : z₀ ∈ D.nearDiagonal
  · refine ⟨D.nearDiagonal, (h 0).isData.2.2.1.mem_nhds hV, ?_⟩
    refine ((((isSurfaceFamily h hΦ).dependsSmoothly_map _).mono (subset_univ (Icc (0 : ℝ) 1))
      inter_subset_left).comp_param (φ := Prod.fst) (T' := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
        contDiff_fst fun q hq => hq.1).congr (fun _ _ _ _ => .rfl) fun q hq z hz v => ?_
    exact hJ.2.1 q.2 hq.2 _ (((h 0).agreeUpToStructure (h q.1)).2.2.2.1.ge hz.2) v
  · refine ⟨{x | ∀ p ∈ points x, p ∈ O}, ?_, ?_⟩
    · exact (isOpen_setOf_forall_mem (h 0).isOpen).mem_nhds ((h 0).mem_of_notMem _ hV)
    · refine DependsSmoothly.congr (F := fun _ => id) (N := fun q => J q.2)
        ⟨fun q => J q.2, fun q _ z _ v => ?_, ?_⟩ ?_ fun _ _ _ _ _ => rfl
      · rw [mfderiv_id]
        rfl
      · refine hJ.1.2.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk
          contMDiff_snd).contMDiffOn fun q hq => ⟨hq.1.2, mem_univ _⟩
      · rintro q - z hz
        filter_upwards [(isOpen_setOf_forall_mem (h 0).isOpen).mem_nhds hz.2] with x hx
        exact map_eq_self fun p hp => ((h 0).trans_symm_apply (h q.1) (hx p hp)).1

/-- **An isotopy away from the circles leads through regular choices.** -/
theorem areJoinedByRegularChoices (hadm : D.IsAdmissibleFor .minus s) (h : ∀ t, IsAtRest D O (Φ t))
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × D.Surface => Φ p.1 p.2)
    {J : D.StructurePath} (hJ : J ∈ GenericPaths D) :
    AreJoinedByRegularChoices s (h 0).diagram J (h 1).diagram J := by
  refine ⟨?_, fun t => (h t).diagram, fun _ => J, fun t => ((Φ 0).trans (Φ t).symm).toHomeomorph,
    fun t => map ((Φ 0).trans (Φ t).symm), rfl, rfl, fun t _ => ⟨(h 0).agreeUpToStructure (h t),
      (h t).isNearlySymmetricPathFor_iff.2 hJ.1, ?_⟩,
    fun t _ => (FurtherNotions.isLocalDiffeomorph_of_agree ((h 0).agreeUpToStructure (h t)) :),
    (isSurfaceFamily h hΦ).dependsSmoothly.mono (subset_univ _) subset_rfl, ?_⟩
  · exact (h 0).isAdmissibleFor hadm
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ φ μ - -
    exact hJ.2.2 x y φ
  · exact dependsSmoothly h hΦ hJ.1

end IsAtRest

end FurtherProofs.FloerNaturality
