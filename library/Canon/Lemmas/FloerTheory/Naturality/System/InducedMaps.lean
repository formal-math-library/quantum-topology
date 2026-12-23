/-
Every based diffeomorphism induces exactly one map of Floer modules.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.IsotopyPushforward
import Canon.Lemmas.FloerAnalysis.Naturality.PushMoves
import Canon.Lemmas.FloerAnalysis.Naturality.TransportIso

/-!
# Induced maps of Floer modules

A based diffeomorphism carries the vertices, the edges and the composites along paths of edges of
one manifold to those of the other.  Read backwards along it, a family that the paths respect
becomes such a family, and this inverts the reading forwards.  So, without any hypothesis on the
system of composites, a based diffeomorphism induces exactly one isomorphism of Floer modules,
functorially, and isotopic ones induce the same.

## Main definitions

* `FloerTheory.NaturalitySystem.pullBack`: families read backwards along a diffeomorphism.
* `FloerTheory.NaturalitySystem.pushModule`: the isomorphism of modules.

## Main results

* `FloerTheory.NaturalitySystem.isInducedMap_iff_apply_eq`: the map is read from any one vertex.
* `FloerTheory.NaturalitySystem.existsUnique_isInducedMap`: existence and uniqueness.
* `FloerTheory.NaturalitySystem.isInducedMap_of_forall_eq_self`: the identity.
* `FloerTheory.NaturalitySystem.isInducedMap_trans`: composites.
* `FloerTheory.NaturalitySystem.isInducedMap_of_areIsotopic`: isotopy invariance.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.NaturalitySystem

variable {X X' X'' : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {s' : X'.SpinClass}
  {s'' : X''.SpinClass}

/-! ### Paths of one tautological edge -/

/-- A diffeomorphism isotopic to the identity keeps every structure. -/
theorem pushesForward_of_isIsotopicToId {φ : BasedDiffeomorphism X X} (hφ : φ.IsIsotopicToId)
    (s : X.SpinClass) : φ.PushesForward s s := by
  obtain ⟨i, hi, h⟩ := hφ
  obtain rfl : i = BasedDiffeomorphism.id X := BasedDiffeomorphism.ext hi
  exact h.pushesForward (BasedDiffeomorphism.pushesForward_id s)

/-- An image under a diffeomorphism isotopic to the identity is joined to the vertex by an edge,
whose map is an isomorphism. -/
theorem exists_composite_of_isImage {φ : BasedDiffeomorphism X X} (hφ : φ.IsIsotopicToId)
    {n n' : FloerVertex X f s} (h : n.IsImage φ n') :
    ∃ m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup,
      IsTautologicalMap φ f s s n.diagram n.path n'.diagram n'.path m.toLinearMap ∧
        IsMoveComposite n n' m := by
  obtain ⟨m, hm, hb⟩ := exists_isTautologicalMap (pushesForward_of_isIsotopicToId hφ s) h
  exact ⟨LinearEquiv.ofBijective m hb, hm,
    .move (.tautological n n' φ hφ h) (LinearEquiv.ofBijective m hb) hm⟩

/-- The members of the module respect every tautological map under a diffeomorphism isotopic to
the identity. -/
theorem apply_tautological {φ : BasedDiffeomorphism X X} (hφ : φ.IsIsotopicToId)
    {n n' : FloerVertex X f s} {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
    (hm : IsTautologicalMap φ f s s n.diagram n.path n'.diagram n'.path m) (x : floerModule f s) :
    m (x.1 n) = x.1 n' := by
  obtain ⟨-, h, hh, -⟩ := id hm
  obtain ⟨e, he, hc⟩ := exists_composite_of_isImage hφ ⟨h, hh⟩
  rw [hm.unique he]
  exact x.2 n n' e hc

/-! ### Reading families along a diffeomorphism -/

/-- The families of `X` read at the vertices of `X'` carried back along `e`. -/
def pullBack {e : BasedDiffeomorphism X' X} (he : e.PushesForward s' s) :
    floerModule f s →ₗ[(ZMod 2)[X]] floerModule f s' where
  toFun x := ⟨fun n => (n.pushEquiv he).symm (x.1 (n.push e he)), fun n n' c hc => by
    apply (n'.pushEquiv he).injective
    rw [LinearEquiv.apply_symm_apply, ← x.2 _ _ _ (hc.push he)]
    simp [FloerVertex.pushIso]⟩
  map_add' x y := Subtype.ext (funext fun n => by simp)
  map_smul' c x := Subtype.ext (funext fun n => by simp)

/-- The value of a family read back. -/
theorem pullBack_apply {e : BasedDiffeomorphism X' X} (he : e.PushesForward s' s)
    (x : floerModule f s) (n : FloerVertex X' f s') :
    (pullBack he x).1 n = (n.pushEquiv he).symm (x.1 (n.push e he)) :=
  rfl

/-- A member of the module at a vertex carried out and back is the carried member. -/
theorem apply_push_push {d : BasedDiffeomorphism X X'} {e : BasedDiffeomorphism X' X}
    (hd : d.PushesForward s s') (he : e.PushesForward s' s)
    (hed : e.comp d = BasedDiffeomorphism.id X) (x : floerModule f s) (n : FloerVertex X f s) :
    x.1 ((n.push d hd).push e he) = (n.push d hd).pushEquiv he (n.pushEquiv hd (x.1 n)) := by
  have hm := IsTautologicalMap.comp_pushEquiv hd ((n.push d hd).isTautologicalMap_pushEquiv he)
  rw [hed] at hm
  exact (apply_tautological (BasedDiffeomorphism.isIsotopicToId_id X) hm x).symm

/-- Reading back along `e` and then along a right inverse `d` of `e` is the identity. -/
theorem pullBack_pullBack {d : BasedDiffeomorphism X X'} {e : BasedDiffeomorphism X' X}
    (hd : d.PushesForward s s') (he : e.PushesForward s' s)
    (hed : e.comp d = BasedDiffeomorphism.id X) (x : floerModule f s) :
    pullBack hd (pullBack he x) = x :=
  Subtype.ext <| funext fun n => by
    rw [pullBack_apply, pullBack_apply, apply_push_push hd he hed,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The isomorphism of modules of a based diffeomorphism: a family is read back along the
inverse. -/
def pushModule {d : BasedDiffeomorphism X X'} (hs : d.PushesForward s s') :
    floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s' :=
  LinearEquiv.ofLinearMap (pullBack hs.inv) (pullBack hs)
    (LinearMap.ext <| pullBack_pullBack hs.inv hs (BasedDiffeomorphism.ext d.apply_inv_apply))
    (LinearMap.ext <| pullBack_pullBack hs hs.inv (BasedDiffeomorphism.ext d.inv_apply_apply))

/-- At a carried vertex the value is the carried value. -/
theorem pushModule_apply_push {d : BasedDiffeomorphism X X'} (hs : d.PushesForward s s')
    (x : floerModule f s) (n : FloerVertex X f s) :
    (pushModule hs x).1 (n.push d hs) = n.pushEquiv hs (x.1 n) := by
  show ((n.push d hs).pushEquiv hs.inv).symm (x.1 ((n.push d hs).push d.inv hs.inv)) = _
  rw [apply_push_push hs hs.inv (BasedDiffeomorphism.ext d.inv_apply_apply),
    LinearEquiv.symm_apply_apply]

/-- An isomorphism is induced by `d` exactly when it carries the value at every vertex to that at
the carried vertex. -/
theorem isInducedMap_iff {d : BasedDiffeomorphism X X'}
    (F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s') :
    IsInducedMap d F ↔ ∃ hs : d.PushesForward s s',
      ∀ (x : floerModule f s) (n : FloerVertex X f s),
        (F x).1 (n.push d hs) = n.pushEquiv hs (x.1 n) := by
  refine ⟨fun hF => ⟨hF.1, fun x n => hF.2.2 x n _ _ (n.isTautologicalMap_pushEquiv hF.1)⟩,
    fun ⟨hs, h⟩ => ⟨hs, fun n => ⟨_, _, n.isTautologicalMap_pushEquiv hs⟩,
      fun x n n' m hm => ?_⟩⟩
  obtain ⟨-, k, hk, -⟩ := id hm
  have him : (n.push d hs).IsImage (BasedDiffeomorphism.id X') n' :=
    (FloerVertex.isImage_push_iff hs).2 (by rw [BasedDiffeomorphism.id_comp]; exact ⟨k, hk⟩)
  obtain ⟨m', hm', hc⟩ :=
    exists_composite_of_isImage (BasedDiffeomorphism.isIsotopicToId_id X') him
  have hm'' := IsTautologicalMap.comp_pushEquiv hs hm'
  rw [BasedDiffeomorphism.id_comp] at hm''
  rw [hm.unique hm'', LinearMap.comp_apply]
  exact ((F x).2 _ _ m' hc).symm.trans (congrArg m' (h x n))

/-- **The map can be read from any one vertex** from which the others are reached along edges: an
isomorphism is induced by `d` exactly when it carries the value at that vertex to the carried
value. -/
theorem isInducedMap_iff_apply_eq {d : BasedDiffeomorphism X X'} (hs : d.PushesForward s s')
    {n : FloerVertex X f s} (hn : ∀ n' : FloerVertex X f s, ∃ m, IsMoveComposite n n' m)
    (F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s') :
    IsInducedMap d F ↔
      ∀ x : floerModule f s, (F x).1 (n.push d hs) = n.pushEquiv hs (x.1 n) := by
  refine ⟨fun hF x => hF.2.2 x n _ _ (n.isTautologicalMap_pushEquiv hs), fun hF =>
    (isInducedMap_iff F).2 ⟨hs, fun x n' => ?_⟩⟩
  obtain ⟨c, hc⟩ := hn n'
  rw [← (F x).2 _ _ _ (hc.push hs), hF, ← x.2 n n' c hc, FloerVertex.pushIso_pushEquiv]

/-- The isomorphism of modules is induced. -/
theorem isInducedMap_pushModule {d : BasedDiffeomorphism X X'} (hs : d.PushesForward s s') :
    IsInducedMap d (pushModule (f := f) hs) :=
  (isInducedMap_iff _).2 ⟨hs, pushModule_apply_push hs⟩

/-- **A based diffeomorphism induces exactly one isomorphism between the modules of a structure
and of its image.**  The composites of edges are not assumed to be independent of the paths. -/
theorem existsUnique_isInducedMap {d : BasedDiffeomorphism X X'} (hs : d.PushesForward s s') :
    ∃! F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s', IsInducedMap d F := by
  refine ⟨pushModule hs, isInducedMap_pushModule hs, fun G hG => LinearEquiv.ext fun x => ?_⟩
  refine Subtype.ext (funext fun n' => ?_)
  have hm := IsTautologicalMap.comp_pushEquiv hs.inv
    ((n'.push d.inv hs.inv).isTautologicalMap_pushEquiv hs)
  rw [BasedDiffeomorphism.ext (d := d.comp d.inv) (d' := BasedDiffeomorphism.id X')
    d.apply_inv_apply] at hm
  obtain ⟨-, k, hk, -⟩ := id hm
  obtain ⟨c, -, hcc⟩ := exists_composite_of_isImage (BasedDiffeomorphism.isIsotopicToId_id X')
    ⟨k, hk⟩
  apply c.injective
  rw [(G x).2 _ _ c hcc, (pushModule hs x).2 _ _ c hcc, pushModule_apply_push,
    hG.2.2 x _ _ _ ((n'.push d.inv hs.inv).isTautologicalMap_pushEquiv hs)]
  rfl

/-- Every structure has an image to which the diffeomorphism induces an isomorphism. -/
theorem exists_isInducedMap (d : BasedDiffeomorphism X X') (f : Flavour) (s : X.SpinClass) :
    ∃ (s' : X'.SpinClass) (F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s'),
      IsInducedMap d F :=
  let ⟨s', hs, _⟩ := d.existsUnique_pushesForward s
  ⟨s', _, isInducedMap_pushModule hs⟩

/-- A diffeomorphism that fixes every point induces the identity. -/
theorem isInducedMap_of_forall_eq_self {d : BasedDiffeomorphism X X} (hd : ∀ p, d p = p)
    (f : Flavour) (s : X.SpinClass) :
    IsInducedMap d (LinearEquiv.refl _ (floerModule f s)) := by
  obtain rfl : d = BasedDiffeomorphism.id X := BasedDiffeomorphism.ext hd
  exact (isInducedMap_iff _).2 ⟨BasedDiffeomorphism.pushesForward_id s, fun x n =>
    (apply_tautological (BasedDiffeomorphism.isIsotopicToId_id X)
      (n.isTautologicalMap_pushEquiv _) x).symm⟩

/-- The composite of induced maps is induced by the composite. -/
theorem isInducedMap_trans {d : BasedDiffeomorphism X X'} {e : BasedDiffeomorphism X' X''}
    {F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s'}
    {G : floerModule f s' ≃ₗ[(ZMod 2)[X]] floerModule f s''}
    (hF : IsInducedMap d F) (hG : IsInducedMap e G) : IsInducedMap (e.comp d) (F.trans G) := by
  refine ⟨hF.1.comp hG.1, fun n => ⟨_, _, n.isTautologicalMap_pushEquiv (hF.1.comp hG.1)⟩,
    fun x n n' m hm => ?_⟩
  obtain ⟨-, h, hh, -⟩ := id hm
  obtain ⟨m', hm', -⟩ :=
    exists_isTautologicalMap hG.1 ((FloerVertex.isImage_push_iff hF.1).2 ⟨h, hh⟩)
  rw [hm.unique (IsTautologicalMap.comp_pushEquiv hF.1 hm'), LinearMap.comp_apply]
  exact (hG.2.2 (F x) _ n' m' hm').trans
    (congrArg m' (hF.2.2 x n _ _ (n.isTautologicalMap_pushEquiv hF.1)))

/-- **Isotopic diffeomorphisms induce the same map.** -/
theorem isInducedMap_of_areIsotopic {d d' : BasedDiffeomorphism X X'} (hdd : d.AreIsotopic d')
    {F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s'} (hF : IsInducedMap d F) :
    IsInducedMap d' F := by
  have hs := hdd.pushesForward hF.1
  refine ⟨hs, fun n => ⟨_, _, n.isTautologicalMap_pushEquiv hs⟩, fun x n n' m hm => ?_⟩
  obtain ⟨-, h, hh, -⟩ := id hm
  have hd' : (d'.comp d.inv).comp d = d' :=
    BasedDiffeomorphism.ext fun p => congrArg d' (d.inv_apply_apply p)
  obtain ⟨m', hm', hc⟩ :=
    exists_composite_of_isImage (BasedDiffeomorphism.isIsotopicToId_comp_inv hdd)
      ((FloerVertex.isImage_push_iff hF.1).2 (show n.IsImage _ n' by rw [hd']; exact ⟨h, hh⟩))
  have hm'' := IsTautologicalMap.comp_pushEquiv hF.1 hm'
  rw [hd'] at hm''
  rw [hm.unique hm'', LinearMap.comp_apply,
    ← hF.2.2 x n _ _ (n.isTautologicalMap_pushEquiv hF.1)]
  exact ((F x).2 _ _ m' hc).symm

end FloerTheory.NaturalitySystem

end
