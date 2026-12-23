/-
The isomorphisms of Floer modules induced by based diffeomorphisms, from the canonical system.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.IsotopyPushforward
import Canon.Lemmas.FloerAnalysis.Naturality.TransportIso
import Canon.Lemmas.FurtherProofs.FloerNaturality.Assembly.CarriedSteps

/-!
# Maps induced by based diffeomorphisms

Suppose the canonical isomorphisms between the Floer groups of every based manifold exist and any
two vertices are joined by moves.  The tautological isomorphism of a diffeomorphism isotopic to the
identity is the map of a move, so it is canonical.  Hence a based diffeomorphism induces exactly one
isomorphism between the modules of compatible families, functorially, and isotopic diffeomorphisms
induce the same one.

## Main definitions

* `FurtherProofs.FloerNaturality.IsJoinedSystem Φ`: canonical isomorphisms on a connected system.
* `FurtherProofs.FloerNaturality.IsInduced Φ Φ' d F`: the isomorphism `F` is induced by `d`.

## Main results

* `FurtherProofs.FloerNaturality.IsJoinedSystem.existsUnique_isInduced`: the induced isomorphism.
* `FurtherProofs.FloerNaturality.IsJoinedSystem.isInduced_refl`,
  `FurtherProofs.FloerNaturality.IsJoinedSystem.isInduced_trans`,
  `FurtherProofs.FloerNaturality.IsJoinedSystem.isInduced_of_areIsotopic`: functoriality and
  invariance.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis StatementNotions

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X X' X'' : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {s' : X'.SpinClass}
  {s'' : X''.SpinClass}

/-- The isomorphisms `Φ` form a transitive system that contains the maps of all moves, there is a
vertex, and any two vertices are joined by moves. -/
structure IsJoinedSystem
    (Φ : ∀ n n' : FloerVertex X f s, n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) : Prop where
  /-- There is a vertex. -/
  nonempty : Nonempty (FloerVertex X f s)
  /-- The system is transitive. -/
  isTransitiveSystem : IsTransitiveSystem Φ
  /-- The map of a move belongs to the system. -/
  eq_of_isStepMap : ∀ n n' m, IsStepMap n n' m → m = (Φ n n').toLinearMap
  /-- Any two vertices are joined. -/
  joined : ∀ n n', Relation.ReflTransGen (fun a b => IsStepMap a b (Φ a b).toLinearMap) n n'

/-- The isomorphism `F` of the modules of compatible families is *induced* by `d`: read from any
vertex it is the tautological map. -/
def IsInduced (Φ : ∀ n n' : FloerVertex X f s, n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup)
    (Φ' : ∀ n n' : FloerVertex X' f s', n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup)
    (d : BasedDiffeomorphism X X')
    (F : compatibleFamilies Φ ≃ₗ[(ZMod 2)[X]] compatibleFamilies Φ') : Prop :=
  d.PushesForward s s' ∧ ∀ (x : compatibleFamilies Φ) (n : FloerVertex X f s)
    (n' : FloerVertex X' f s') m,
    IsTautologicalMap d f s s' n.diagram n.path n'.diagram n'.path m → (F x).1 n' = m (x.1 n)

namespace IsJoinedSystem

variable {Φ : ∀ n n' : FloerVertex X f s, n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  {Φ' : ∀ n n' : FloerVertex X' f s', n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  {Φ'' : ∀ n n' : FloerVertex X'' f s'', n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}

/-- Every projection of the module is bijective. -/
theorem bijective_eval (hΦ : IsJoinedSystem Φ) (n : FloerVertex X f s) :
    Function.Bijective fun x : compatibleFamilies Φ => x.1 n := by
  refine ⟨fun x y h => Subtype.ext (funext fun k => ?_), fun v => ⟨⟨fun k => Φ n k v, fun k k' =>
    LinearEquiv.congr_fun (hΦ.isTransitiveSystem.2 n k k') v⟩,
      LinearEquiv.congr_fun (hΦ.isTransitiveSystem.1 n) v⟩⟩
  rw [← x.2 n k, ← y.2 n k]
  exact congrArg _ h

/-- For a diffeomorphism isotopic to the identity the tautological map belongs to the system. -/
theorem isTautologicalMap_self (hΦ : IsJoinedSystem Φ) {φ : BasedDiffeomorphism X X}
    (hφ : φ.IsIsotopicToId) {n n' : FloerVertex X f s} (h : n.IsImage φ n') :
    IsTautologicalMap φ f s s n.diagram n.path n'.diagram n'.path (Φ n n').toLinearMap := by
  obtain ⟨i, hi, hiso⟩ := id hφ
  obtain rfl : i = BasedDiffeomorphism.id X := BasedDiffeomorphism.ext hi
  obtain ⟨m, hm, -⟩ :=
    exists_isTautologicalMap (hiso.pushesForward (BasedDiffeomorphism.pushesForward_id s)) h
  exact hΦ.eq_of_isStepMap n n' m (.diffeomorphism φ hφ m hm) ▸ hm

/-- The tautological map to an image is the isomorphism to the carried vertex followed by the
isomorphism of the system from there. -/
theorem exists_tautological (hΦ' : IsJoinedSystem Φ') {d : BasedDiffeomorphism X X'}
    (hs : d.PushesForward s s') {n : FloerVertex X f s} {n' : FloerVertex X' f s'}
    (h : n.IsImage d n') :
    IsTautologicalMap d f s s' n.diagram n.path n'.diagram n'.path
      ((n.pushEquiv hs).trans (Φ' (n.push d hs) n')).toLinearMap := by
  have h' : (n.push d hs).IsImage (BasedDiffeomorphism.id X') n' :=
    (FloerVertex.isImage_push_iff hs).2 (by rwa [BasedDiffeomorphism.id_comp])
  have hm := IsTautologicalMap.comp_pushEquiv hs
    (hΦ'.isTautologicalMap_self (BasedDiffeomorphism.isIsotopicToId_id X') h')
  rwa [BasedDiffeomorphism.id_comp] at hm

/-- There and back is the identity. -/
theorem apply_apply (hΦ : IsJoinedSystem Φ) (n k : FloerVertex X f s) (x : n.floerGroup) :
    Φ k n (Φ n k x) = x :=
  (LinearEquiv.congr_fun (hΦ.isTransitiveSystem.2 n k n) x).trans
    (LinearEquiv.congr_fun (hΦ.isTransitiveSystem.1 n) x)

/-- The isomorphisms to the carried vertices commute with the systems. -/
theorem pushEquiv_apply (hΦ : IsJoinedSystem Φ) (hΦ' : IsJoinedSystem Φ')
    {d : BasedDiffeomorphism X X'} (hs : d.PushesForward s s') (n k : FloerVertex X f s)
    (x : n.floerGroup) :
    k.pushEquiv hs (Φ n k x) = Φ' (n.push d hs) (k.push d hs) (n.pushEquiv hs x) := by
  induction hΦ.joined n k with
  | refl => simp [hΦ.isTransitiveSystem.1, hΦ'.isTransitiveSystem.1]
  | @tail b c _ hbc ih =>
    rw [← hΦ.isTransitiveSystem.2 n b c, ← hΦ'.isTransitiveSystem.2 _ (b.push d hs) _]
    refine Eq.trans ?_ (congrArg (Φ' (b.push d hs) (c.push d hs)) ih)
    refine Eq.trans ?_ (LinearMap.congr_fun (hΦ'.eq_of_isStepMap _ _ _ (isStepMap_push hs hbc))
      (b.pushEquiv hs _))
    exact congrArg (fun y => c.pushEquiv hs (Φ b c y)) ((b.pushEquiv hs).symm_apply_apply _).symm

/-- **A based diffeomorphism induces exactly one isomorphism of the modules.** -/
theorem existsUnique_isInduced (hΦ : IsJoinedSystem Φ) (hΦ' : IsJoinedSystem Φ')
    {d : BasedDiffeomorphism X X'} (hs : d.PushesForward s s') : ∃! F, IsInduced Φ Φ' d F := by
  obtain ⟨n₀⟩ := hΦ.nonempty
  let p : compatibleFamilies Φ ≃ₗ[(ZMod 2)[X]] n₀.floerGroup :=
    LinearEquiv.ofBijective ((LinearMap.proj n₀).comp (compatibleFamilies Φ).subtype)
      (hΦ.bijective_eval n₀)
  let p' : compatibleFamilies Φ' ≃ₗ[(ZMod 2)[X]] (n₀.push d hs).floerGroup :=
    LinearEquiv.ofBijective
      ((LinearMap.proj (n₀.push d hs)).comp (compatibleFamilies Φ').subtype)
      (hΦ'.bijective_eval (n₀.push d hs))
  refine ⟨(p.trans (n₀.pushEquiv hs)).trans p'.symm, ⟨hs, fun x n n' m hm => ?_⟩, fun G hG => ?_⟩
  swap
  · refine LinearEquiv.ext fun x => (hΦ'.bijective_eval (n₀.push d hs)).1 ?_
    refine (hG.2 x n₀ _ _ (n₀.isTautologicalMap_pushEquiv hs)).trans ?_
    exact (p'.apply_symm_apply _).symm
  obtain ⟨-, h, hh, -⟩ := id hm
  rw [hm.unique (hΦ'.exists_tautological hs ⟨h, hh⟩)]
  set y := ((p.trans (n₀.pushEquiv hs)).trans p'.symm) x
  have hy : y.1 (n₀.push d hs) = n₀.pushEquiv hs (x.1 n₀) := p'.apply_symm_apply _
  show y.1 n' = Φ' (n.push d hs) n' (n.pushEquiv hs (x.1 n))
  rw [← x.2 n₀ n, hΦ.pushEquiv_apply hΦ' hs, ← hy, y.2, y.2]

/-- The identity induces the identity. -/
theorem isInduced_refl (hΦ : IsJoinedSystem Φ) {d : BasedDiffeomorphism X X} (hd : ∀ p, d p = p) :
    IsInduced Φ Φ d (LinearEquiv.refl _ _) := by
  obtain rfl : d = BasedDiffeomorphism.id X := BasedDiffeomorphism.ext hd
  refine ⟨BasedDiffeomorphism.pushesForward_id s, fun x n n' m hm => ?_⟩
  obtain ⟨-, h, hh, -⟩ := id hm
  rw [hm.unique (hΦ.isTautologicalMap_self (BasedDiffeomorphism.isIsotopicToId_id X) ⟨h, hh⟩)]
  exact (x.2 n n').symm

/-- The composite of induced isomorphisms is induced by the composite. -/
theorem isInduced_trans (hΦ'' : IsJoinedSystem Φ'') {d : BasedDiffeomorphism X X'}
    {e : BasedDiffeomorphism X' X''} {c : BasedDiffeomorphism X X''} (hc : ∀ p, c p = e (d p))
    {F : compatibleFamilies Φ ≃ₗ[(ZMod 2)[X]] compatibleFamilies Φ'}
    {G : compatibleFamilies Φ' ≃ₗ[(ZMod 2)[X]] compatibleFamilies Φ''}
    (hF : IsInduced Φ Φ' d F) (hG : IsInduced Φ' Φ'' e G) : IsInduced Φ Φ'' c (F.trans G) := by
  obtain rfl : c = e.comp d := BasedDiffeomorphism.ext hc
  refine ⟨hF.1.comp hG.1, fun x n n' m hm => ?_⟩
  obtain ⟨-, h, hh, -⟩ := id hm
  have hi := hΦ''.exists_tautological hG.1 ((FloerVertex.isImage_push_iff hF.1).2 ⟨h, hh⟩)
  rw [hm.unique (IsTautologicalMap.comp_pushEquiv hF.1 hi)]
  show (G (F x)).1 n' = _
  rw [hG.2 (F x) _ n' _ hi, hF.2 x n _ _ (n.isTautologicalMap_pushEquiv hF.1)]
  rfl

/-- **Isotopic diffeomorphisms induce the same isomorphism.** -/
theorem isInduced_of_areIsotopic (hΦ' : IsJoinedSystem Φ') {d d' : BasedDiffeomorphism X X'}
    (hdd : d.AreIsotopic d') {F : compatibleFamilies Φ ≃ₗ[(ZMod 2)[X]] compatibleFamilies Φ'}
    (hF : IsInduced Φ Φ' d F) : IsInduced Φ Φ' d' F := by
  refine ⟨hdd.pushesForward hF.1, fun x n n' m hm => ?_⟩
  obtain ⟨-, h, hh, -⟩ := id hm
  have hd' : (d'.comp d.inv).comp d = d' :=
    BasedDiffeomorphism.ext fun p => congrArg d' (d.inv_apply_apply p)
  have hi := hΦ'.isTautologicalMap_self (BasedDiffeomorphism.isIsotopicToId_comp_inv hdd)
    ((FloerVertex.isImage_push_iff hF.1).2 (show n.IsImage _ n' by rw [hd']; exact ⟨h, hh⟩))
  have hm' := IsTautologicalMap.comp_pushEquiv hF.1 hi
  rw [hd'] at hm'
  rw [hm.unique hm', ← (F x).2 (n.push d hF.1) n',
    hF.2 x n _ _ (n.isTautologicalMap_pushEquiv hF.1)]
  rfl

end IsJoinedSystem

end FurtherProofs.FloerNaturality

end
