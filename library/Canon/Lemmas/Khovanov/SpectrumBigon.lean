/-
Invariance of the Khovanov spectrum under the second Reidemeister move.
-/
import Canon.Khovanov.Spectrum
import Canon.Lemmas.Burnside.CubeEdgeClosed
import Canon.Lemmas.Burnside.CubeFace
import Canon.Lemmas.Burnside.FaceSuspension
import Canon.Lemmas.Burnside.RealizationContractible
import Canon.Lemmas.Burnside.RestrictCancel
import Canon.Lemmas.Khovanov.BigonFamilies
import Canon.Lemmas.Khovanov.BurnsideFaceRestrict
import Canon.Lemmas.Khovanov.CubeFaceDegree
import Canon.Lemmas.Khovanov.CurlBigonHomology
import Canon.Lemmas.Khovanov.SpectrumAssembly
import Canon.Lemmas.Topology.FormalSuspension

/-!
# The Khovanov spectrum and the second Reidemeister move

Let the oriented diagram code `Y` be the oriented code `X` with one strand pushed over another,
so that `Y` has two more crossings `a` and `b`, the corners of a bigon.  This file compares the
Khovanov spectra of `X` and of `Y` in a quantum grading `j`, following the proof of invariance
under the second Reidemeister move of Lipshitz and Sarkar (Proposition 6.3).

Take a Khovanov functor `F'` of `Y` and a spatial refinement `R'` of it.  The elements of `F'`
fall into three families (`Canon/Lemmas/Khovanov/BigonFamilies.lean`):

* the family of the counit, closed under the correspondences, on which the correspondences of
  the edges at `a` are bijections;
* the family of the unit, closed under the correspondences backwards, on which the
  correspondences of the edges at `b` are bijections;
* the elements over the states that smooth `a` by `0` and `b` by `1`.

The first family spans a contractible subcomplex of the realisation of `R'` and the second one
a contractible quotient of what is left, so the realisation of `R'` is stably equivalent to the
realisation of the restriction of `R'` to the third family.  That family lives over a face of
the cube with one coordinate fixed to `1`, and the restriction of `F'` to it, pulled back to the
face, is a Khovanov functor of `X`; its realisation is the realisation over the face, desuspended
once.  The suspension is cancelled by the negative crossing that `Y` has more than `X`.

## Main results

* `KhovanovB.BurnsideBigon.exists_isBigon_isFace`: the bigon of the cube of `Y`, and the cube of
  `X` as a face of it given by a face functor of the cube categories.
* `KhovanovB.BurnsideBigon.qDegree_lift`: quantum gradings on the face.
* `KhovanovB.exists_stablyEquivalent_of_orientedBigon`: in every quantum grading, some Khovanov
  spectrum of `X` is stably equivalent to some Khovanov spectrum of `Y`.
-/

namespace KhovanovB

namespace BurnsideBigon

open CategoryTheory Diagram Function ReidemeisterII CubeCommutes

variable {parallel firstPositive : Bool} {X Y : Σ D : PD, D.Orientation}

/-- **The cube of a diagram with an oriented bigon.**  If the oriented code `Y` is the oriented
code `X` with one strand pushed over another, then the cube of circles of `Y` has a bigon at the
two new crossings `a`, `b`, and the cube of circles of `X` is the face of the states that
smooth `a` by `0` and `b` by `1`: the image of the face functor of the embedding `f` of the
crossings of `X` and of a state `σ` of `Y`.  The darts of `X` correspond to darts of `Y` by the
relabelling `f`, `r`, over strands to over strands. -/
theorem exists_isBigon_isFace
    (h : PD.IsOrientedMove (.inr (.inl (parallel, firstPositive))) X Y) :
    ∃ (a b : Y.1.Crossing) (W : Set Y.1.Edge) (A B : Y.1.Edge)
      (f : X.1.Crossing ↪ Y.1.Crossing) (r : X.1.Crossing → ZMod 4) (σ : Y.1.State)
      (φ : X.1.Edge → Y.1.Edge),
      IsBigon Y.1.circleOf (fun c => Y.1.edgeOf (c, 0)) (fun c => Y.1.edgeOf (c, 2)) a b W A B ∧
      CubeFace.IsFace X.1.circleOf (fun c => X.1.edgeOf (c, 0)) (fun c => X.1.edgeOf (c, 2))
        Y.1.circleOf (fun c => Y.1.edgeOf (c, 0)) (fun c => Y.1.edgeOf (c, 2)) f
        (fun s => ((Burnside.Cube.face f σ).obj ⟨s⟩).vertex) φ ∅ ∧
      (∀ s, ((Burnside.Cube.face f σ).obj ⟨s⟩).vertex a = false) ∧
      (∀ s, ((Burnside.Cube.face f σ).obj ⟨s⟩).vertex b = true) ∧
      σ a = false ∧ σ b = true ∧ (∀ c', c' = a ∨ c' = b ∨ ∃ c, f c = c') ∧
      (∀ (t : X.1.State) (x : X.1.Dart),
        Y.1.circleOf ((Burnside.Cube.face f σ).obj ⟨t⟩).vertex (φ (X.1.edgeOf x)) =
          Y.1.dartCircle ((Burnside.Cube.face f σ).obj ⟨t⟩).vertex (PD.relabelDart f r x)) ∧
      ∀ x i, Y.1.isOver (f x, i + r x) = X.1.isOver (x, i) := by
  obtain ⟨a₀, b₀, hne, hab, hba, oa, ob, -, -, f, r, hE, -⟩ := h.addsOrientedBigon
  have hov : Y.1.isOver a₀ ≠ Y.1.isOver b₀ := by
    rw [oa, ob]
    exact Bool.noConfusion
  obtain ⟨rep, hrep⟩ := hE.exists_closed_representatives
    (List.nodup_cons.2 ⟨by simpa using hne, List.nodup_singleton b₀.1⟩)
  obtain ⟨a, b, W, A, B, ext, φ, hB, hF, hFa, hFb, hcases, -, hdart, -⟩ :=
    PD.exists_isBigon_face_of_erasesVia Y.1.isPlanar hne hab hba hov hE rep hrep
  have hext : ext = fun s =>
      ((Burnside.Cube.face ⟨f, hF.inj⟩ (ext fun _ => false)).obj ⟨s⟩).vertex := by
    funext s i
    by_cases hi : i ∈ Set.range (⟨f, hF.inj⟩ : X.1.Crossing ↪ Y.1.Crossing)
    · obtain ⟨c, rfl⟩ := hi
      exact (hF.ext_apply s c).trans
        (Burnside.Cube.face_obj_apply ⟨f, hF.inj⟩ _ ⟨s⟩ c).symm
    · rw [Burnside.Cube.face_obj_apply_of_notMem _ _ _ hi]
      exact hF.ext_off s _ i fun c hc => hi ⟨c, hc⟩
  have key : ∀ ext' : X.1.State → Y.1.State, ext = ext' →
      CubeFace.IsFace X.1.circleOf (fun c => X.1.edgeOf (c, 0)) (fun c => X.1.edgeOf (c, 2))
        Y.1.circleOf (fun c => Y.1.edgeOf (c, 0)) (fun c => Y.1.edgeOf (c, 2)) f ext' φ ∅ ∧
      ∀ (t : X.1.State) (x : X.1.Dart), Y.1.circleOf (ext' t) (φ (X.1.edgeOf x)) =
        Y.1.dartCircle (ext' t) (PD.relabelDart f r x) := by
    rintro _ rfl
    exact ⟨hF, hdart⟩
  exact ⟨a, b, W, A, B, ⟨f, hF.inj⟩, r, ext fun _ => false, φ, hB, (key _ hext).1,
    fun s => (congrFun (congrFun hext s) a).symm.trans (hFa s),
    fun s => (congrFun (congrFun hext s) b).symm.trans (hFb s), hFa _, hFb _, hcases,
    (key _ hext).2, hE.2.2.2.2⟩

/-- **Quantum gradings on the face of a bigon.**  Let `Y` be `X` with one strand pushed over
another, and let the cube of circles of `X` be the face of the cube of `Y` of the states that
smooth the new crossings `a` by `0` and `b` by `1`.  A generator of `Y` that lies over a
generator of `X` has the same quantum grading, shifted by the numbers of positive and negative
crossings: the grading of the labelling goes up by one, for the crossing `b`, and `Y` has one
more positive and one more negative crossing. -/
theorem qDegree_lift (h : PD.IsOrientedMove (.inr (.inl (parallel, firstPositive))) X Y)
    {a b : Y.1.Crossing} {f : X.1.Crossing → Y.1.Crossing} {ext : X.1.State → Y.1.State}
    {φ : X.1.Edge → Y.1.Edge}
    (hF : CubeFace.IsFace X.1.circleOf (fun c => X.1.edgeOf (c, 0)) (fun c => X.1.edgeOf (c, 2))
      Y.1.circleOf (fun c => Y.1.edgeOf (c, 0)) (fun c => Y.1.edgeOf (c, 2)) f ext φ ∅)
    (hFa : ∀ s, ext s a = false) (hFb : ∀ s, ext s b = true)
    (hcases : ∀ c', c' = a ∨ c' = b ∨ ∃ c, f c = c') {ℓ : Bool} {s : X.1.State}
    {l : X.1.Circle s → Bool} {l' : Y.1.Circle (ext s) → Bool}
    (hl : CubeFace.Lift X.1.circleOf Y.1.circleOf ext φ ∅ ℓ ⟨s, l⟩ ⟨ext s, l'⟩) :
    (EnhancedState.mk (ext s) l').qDegree +
        (Finset.univ.filter fun c => Y.1.sign Y.2 c = 1).card -
          2 * (Finset.univ.filter fun c => Y.1.sign Y.2 c = -1).card =
      (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => X.1.sign X.2 c = 1).card -
        2 * (Finset.univ.filter fun c => X.1.sign X.2 c = -1).card := by
  classical
  obtain ⟨hp, hn⟩ := card_filter_sign_of_orientedBigon h
  have hb : ∀ c, f c ≠ b := by
    intro c hc
    have h1 := hF.ext_apply (fun _ => false) c
    rw [hc, hFb] at h1
    exact Bool.noConfusion h1
  have hcard : ((Finset.univ.filter fun c' => (∀ c, f c ≠ c') ∧ ext s c' = true).card : ℤ) =
      1 := by
    have : (Finset.univ.filter fun c' => (∀ c, f c ≠ c') ∧ ext s c' = true) = {b} := by
      ext c'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        rcases hcases c' with rfl | rfl | ⟨c, rfl⟩
        · rw [hFa] at h2
          exact Bool.noConfusion h2
        · rfl
        · exact absurd rfl (h1 c)
      · rintro rfl
        exact ⟨hb, hFb s⟩
    rw [this, Finset.card_singleton]
    rfl
  have hq := hl.qDegree hF
  rw [hcard, if_neg Set.not_nonempty_empty, add_zero] at hq
  rw [qDegree_eq_cube, qDegree_eq_cube]
  have hq' : CubeDegree.qDegree (EnhancedState.equivSigma Y.1 (EnhancedState.mk (ext s) l')) =
      CubeDegree.qDegree (EnhancedState.equivSigma X.1 (EnhancedState.mk s l)) + 1 := hq
  rw [hq', hp, hn]
  push_cast
  ring

end BurnsideBigon

open CategoryTheory Diagram Function ReidemeisterII CubeCommutes BurnsideBigon

variable {parallel firstPositive : Bool} {X Y : Σ D : PD, D.Orientation}

open Classical in
/-- **The second Reidemeister move.**  Let the oriented code `Y` be the oriented code `X` with
one strand pushed over another.  Then, in every quantum grading `j`, some Khovanov spectrum of
`X` is stably equivalent to some Khovanov spectrum of `Y`.

Take a Khovanov functor of `Y` and a spatial refinement of it.  The family of the counit is
closed forwards and matched along the first new crossing, the family of the unit is closed
backwards and matched along the second one, so both cancel; the elements that remain lie over
the face of the cube of `Y` that is the cube of `X`, with one coordinate fixed to `1`, and the
restriction to them, pulled back to the face, is a Khovanov functor of `X`. -/
theorem exists_stablyEquivalent_of_orientedBigon
    (h : PD.IsOrientedMove (.inr (.inl (parallel, firstPositive))) X Y) (j : ℤ) :
    ∃ S T, IsSpectrum X.1 X.2 {j} S ∧ IsSpectrum Y.1 Y.2 {j} T ∧ S.StablyEquivalent T := by
  obtain ⟨a, b, W, A, B, f, r, σ, φ, hB, hF, hFa, hFb, hσa, hσb, hcases, hdart, hover⟩ :=
    exists_isBigon_isFace h
  have hY := Y.1.isPlanar
  obtain ⟨F', hF'⟩ := exists_isBurnsideFunctor Y.1 Y.2 {j}
  obtain ⟨e', hedge', hlady'⟩ := id hF'
  obtain ⟨R'⟩ := Burnside.nonempty_spatialRefinement (Burnside.chainLengthLE_cube _) F'
    Y.1.numCrossings le_rfl
  have hPinc : ∀ x y : EnhancedState Y.1, incidence Y.1 x y ≠ 0 →
      (x.qDegree + (Finset.univ.filter fun c => Y.1.sign Y.2 c = 1).card -
          2 * (Finset.univ.filter fun c => Y.1.sign Y.2 c = -1).card ∈ ({j} : Set ℤ) ↔
        y.qDegree + (Finset.univ.filter fun c => Y.1.sign Y.2 c = 1).card -
          2 * (Finset.univ.filter fun c => Y.1.sign Y.2 c = -1).card ∈ ({j} : Set ℤ)) :=
    fun x y hxy => by rw [(incidence_ne_zero hY hxy).2]
  -- the two matched families are closed under the correspondences of all morphisms
  have hfwd : ∀ {v w : Burnside.Cube Y.1.numCrossings} (g : v ⟶ w)
      (t : (F'.map g.toLoc).carrier), (F'.map g.toLoc).source t ∈ counitFamily e' a b W v →
        (F'.map g.toLoc).target t ∈ counitFamily e' a b W w := fun g t hs =>
    Burnside.Cube.target_mem_of_edges (P := fun _ => Set.univ) (fun v => Set.subset_univ _)
      (fun _ _ _ _ _ => Set.mem_univ _)
      (fun s c hc g t hs _ => target_mem_counitFamily hedge' hY hB hc g t hs) g t hs
      (Set.mem_univ _)
  have hbwd : ∀ {v w : Burnside.Cube Y.1.numCrossings} (g : v ⟶ w)
      (t : (F'.map g.toLoc).carrier), (F'.map g.toLoc).target t ∈ unitFamily e' a b W w →
        (F'.map g.toLoc).source t ∈ unitFamily e' a b W v := fun g t ht =>
    Burnside.Cube.source_mem_of_edges (P := fun _ => Set.univ) (fun v => Set.subset_univ _)
      (fun _ _ _ _ _ => Set.mem_univ _)
      (fun s c hc g t ht _ => source_mem_unitFamily hedge' hY hB hc g t ht) g t ht
      (Set.mem_univ _)
  have hP0 : Burnside.IsConvexFamily F' fun _ => Set.univ := Burnside.isConvexFamily_univ
  have hP1 : Burnside.IsConvexFamily F' fun v => Set.univ \ counitFamily e' a b W v := by
    intro x y z g g' t t' htt _ ht
    exact ⟨Set.mem_univ _, fun hmid => ht.2 (hfwd g' t' (htt ▸ hmid))⟩
  have hP2 : Burnside.IsConvexFamily F' fun v =>
      (Set.univ \ counitFamily e' a b W v) \ unitFamily e' a b W v := by
    intro x y z g g' t t' htt hs ht
    exact ⟨⟨Set.mem_univ _, fun hmid => ht.1.2 (hfwd g' t' (htt ▸ hmid))⟩,
      fun hmid => hs.2 (hbwd g t hmid)⟩
  -- the chain of stable equivalences
  have s0 := (R'.restrict_univ_realization_stablyEquivalent hP0).symm
  have s1 := R'.restrict_realization_stablyEquivalent_diff hP0
    (Q := counitFamily e' a b W) (fun v => Set.subset_univ _)
    (Or.inl fun s c hc g t hs _ => target_mem_counitFamily hedge' hY hB hc g t hs) a
    (fun s hs g =>
      ⟨fun x hx => existsUnique_target_mem_counitFamily hedge' hY hB hPinc hs g x hx,
        fun y hy => existsUnique_source_mem_counitFamily hedge' hY hB hPinc hs g y hy⟩)
    hP1
  have s2 := R'.restrict_realization_stablyEquivalent_diff hP1
    (Q := unitFamily e' a b W)
    (fun v x hx => ⟨Set.mem_univ _, fun h1 =>
      Set.disjoint_left.1 (disjoint_counitFamily_unitFamily hB v) h1 hx⟩)
    (Or.inr fun s c hc g t ht _ => source_mem_unitFamily hedge' hY hB hc g t ht) b
    (fun s hs g =>
      ⟨fun x hx => existsUnique_target_mem_unitFamily hedge' hY hB hPinc hs g x hx,
        fun y hy => existsUnique_source_mem_unitFamily hedge' hY hB hPinc hs g y hy⟩)
    hP2
  -- the elements that remain lie over the face
  have hS : ∀ (v : Burnside.Cube Y.1.numCrossings) (x : (F'.obj ⟨v⟩).carrier),
      x ∈ (Set.univ \ counitFamily e' a b W v) \ unitFamily e' a b W v ↔
        v.vertex a = false ∧ v.vertex b = true := by
    intro v x
    have h1 : x ∈ (counitFamily e' a b W v ∪ unitFamily e' a b W v)ᶜ ↔
        v.vertex a = false ∧ v.vertex b = true := by
      rw [compl_counitFamily_union_unitFamily hB v]
      exact Iff.rfl
    rw [← h1]
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_compl_iff, Set.mem_union, not_or]
  have hempty : ∀ w : Burnside.Cube Y.1.numCrossings,
      (∃ i, i ∉ Set.range f ∧ w.vertex i ≠ σ i) →
        IsEmpty ((Burnside.restrict F' _ hP2).obj ⟨w⟩).carrier := by
    rintro w ⟨i, hi, hne⟩
    refine ⟨fun x => ?_⟩
    have hx := (hS w x.1).1 x.2
    rcases hcases i with rfl | rfl | ⟨c, rfl⟩
    · exact hne (hx.1.trans hσa.symm)
    · exact hne (hx.2.trans hσb.symm)
    · exact hi ⟨c, rfl⟩
  have s3 := (R'.restrict hP2).realization_stablyEquivalent_suspend_pullback_face f σ hempty
  have hcount : (Finset.univ.filter fun i => i ∉ Set.range f ∧ σ i = true) = {b} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hσi⟩
      rcases hcases i with rfl | rfl | ⟨c, rfl⟩
      · rw [hσa] at hσi
        exact Bool.noConfusion hσi
      · rfl
      · exact absurd ⟨c, rfl⟩ hi
    · rintro rfl
      refine ⟨?_, hσb⟩
      rintro ⟨c, hc⟩
      have h1 := Burnside.Cube.face_obj_apply f σ ⟨fun _ => false⟩ c
      rw [hc, hFb] at h1
      exact Bool.noConfusion h1
  rw [hcount, Finset.card_singleton] at s3
  -- the Khovanov functor of `X`
  have hFX : IsBurnsideFunctor X.1 X.2 {j}
      (Burnside.pullback (Burnside.Cube.face f σ) (Burnside.restrict F' _ hP2)) := by
    refine BurnsideFace.isBurnsideFunctor_pullback_restrict (Burnside.Cube.face f σ) hF hdart
      hover false ?_ e' hedge' hlady' hP2 ?_
    · intro s l l' hl
      rw [qDegree_lift h hF hFa hFb hcases hl]
    · intro s x'
      rw [hS]
      refine ⟨fun _ => ?_, fun _ => ⟨hFa s, hFb s⟩⟩
      obtain ⟨x, ℓ, hx1, hx⟩ := CubeFace.exists_lift_of_state hF
        ⟨((Burnside.Cube.face f σ).obj ⟨s⟩).vertex,
          (e' ((Burnside.Cube.face f σ).obj ⟨s⟩).vertex x').1⟩ s rfl
      obtain ⟨l, rfl⟩ := exists_eq_mk x hx1
      exact ⟨l, hx.1, hx.2.1, fun w hw => absurd hw (Set.notMem_empty w)⟩
  obtain ⟨-, hn⟩ := card_filter_sign_of_orientedBigon h
  refine ⟨((R'.restrict hP2).pullback (Burnside.Cube.face f σ)).realization.suspend
      (-((Finset.univ.filter fun c : Fin X.1.numCrossings => X.1.sign X.2 c = -1).card : ℤ)),
    R'.realization.suspend
      (-((Finset.univ.filter fun c : Fin Y.1.numCrossings => Y.1.sign Y.2 c = -1).card : ℤ)),
    ⟨_, hFX, _, _, rfl⟩, ⟨F', hF', _, R', rfl⟩, ?_⟩
  have s := (((s0.trans s1).trans s2).trans s3).suspend
    (-((Finset.univ.filter fun c : Fin Y.1.numCrossings => Y.1.sign Y.2 c = -1).card : ℤ))
  have hdeg : ((1 : ℕ) : ℤ) +
      -((Finset.univ.filter fun c : Fin Y.1.numCrossings => Y.1.sign Y.2 c = -1).card : ℤ) =
      -((Finset.univ.filter fun c : Fin X.1.numCrossings => X.1.sign X.2 c = -1).card : ℤ) := by
    rw [hn]
    push_cast
    ring
  rw [Topology.FormalSuspension.suspend_suspend, hdeg] at s
  exact s.symm

end KhovanovB
