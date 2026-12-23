import Canon.Bridge.Proofs.LinkHomology.Realization
import Canon.Lemmas.Burnside.IdentityBoxes
import Canon.Lemmas.Links3.Proofs.LinkHomology.BoxSpaces
import Canon.Lemmas.Links3.Proofs.LinkHomology.RefinementExt

/-!
# Spatial refinements of functors on the cube

A spatial refinement of span data on the cube (`Canon.LinkHomology.SpatialRefinement`) assigns boxes
to strictly decreasing chains of vertices; the official `Burnside.SpatialRefinement` assigns them to
all sequences of composable morphisms, identities included. Every official refinement gives one of
the span data (`Burnside.SpatialRefinement.toCubeRefinement`). Here every refinement of the span
data is shown to arise in this way.

## Main results

* `Published3.Links.CubeRefinements.exists_toCubeRefinement_eq`: every refinement arises.
* `Published3.Links.CubeRefinements.bijective_toCubeRefinement`: and it arises from one only.
-/

open CategoryTheory Bicategory Burnside HomotopyCoherentDiagram
open Canon.LinkHomology (IsChainBetween)
open Published3.Links.LittleBoxes
open scoped unitInterval

namespace Published3.Links.CubeRefinements

variable {n k : ℕ}

/-- A non-identity morphism of the cube category leads to a smaller vertex. -/
theorem vertex_lt {x y : Cube n} (f : x ⟶ y) (hf : ∀ h, f ≠ eqToHom h) : y.vertex < x.vertex := by
  refine lt_of_le_of_ne f.down.down fun h => ?_
  have hxy : x = y := by
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    exact congrArg Cube.mk h.symm
  exact hf hxy (Subsingleton.elim _ _)

/-- Every sequence of non-identity morphisms of the cube category is the sequence through a chain of
vertices. -/
theorem exists_chainPath {x y : Cube n} (p : Quiver.Path x y) (hp : NoIdentity p)
    (h0 : 0 < p.length) : ∃ (m : ℕ) (c : Fin m → Fin n → Bool)
      (hc : IsChainBetween x.vertex c y.vertex), p = chainPath hc := by
  induction p with
  | nil => exact absurd h0 (lt_irrefl 0)
  | @cons y z p f ih =>
    rw [noIdentity_cons] at hp
    have hf := vertex_lt f hp.2
    rcases Nat.eq_zero_or_pos p.length with hl | hl
    · obtain rfl := Quiver.Path.eq_of_length_zero p hl
      obtain rfl := Quiver.Path.eq_nil_of_length_zero p hl
      exact ⟨0, Fin.elim0, ⟨hf, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
        path_eq_of_objects_eq _ _ rfl⟩
    · obtain ⟨m, c, hc, rfl⟩ := ih hp.1 hl
      have hc' : IsChainBetween x.vertex (Fin.snoc (α := fun _ => Fin n → Bool) c y.vertex)
          z.vertex := by
        refine ⟨hf.trans hc.1, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
        · refine Fin.lastCases ?_ (fun i => ?_) i
          · rw [Fin.snoc_last]; exact hc.1
          · rw [Fin.snoc_castSucc]; exact hc.2.1 i
        · refine Fin.lastCases ?_ (fun i => ?_) i
          · rw [Fin.snoc_last]; exact hf
          · rw [Fin.snoc_castSucc]; exact hf.trans (hc.2.2.1 i)
        · revert hij
          refine Fin.lastCases ?_ (fun j => ?_) j
          · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun i => ?_) i
            intro _
            rw [Fin.snoc_last, Fin.snoc_castSucc]
            exact hc.2.2.1 i
          · refine Fin.lastCases (fun h => absurd h (Fin.castSucc_lt_last j).not_gt) (fun i => ?_) i
            intro h
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hc.2.2.2 i j h
      refine ⟨m + 1, _, hc', path_eq_of_objects_eq _ _ ?_⟩
      refine (congrArg (z :: ·) (pathObjects_chainPath hc)).trans
        (Eq.trans ?_ (pathObjects_chainPath hc').symm)
      rw [List.ofFn_succ_last, List.reverse_append]
      simp

/-- The sequence through a chain determines the chain. -/
theorem eq_of_chainPath_eq {u w : Fin n → Bool} {m m' : ℕ} {c : Fin m → Fin n → Bool}
    {c' : Fin m' → Fin n → Bool} (hc : IsChainBetween u c w) (hc' : IsChainBetween u c' w)
    (h : chainPath hc = chainPath hc') : m = m' ∧ HEq c c' := by
  have h' := congrArg pathObjects h
  rw [pathObjects_chainPath, pathObjects_chainPath, List.cons.injEq] at h'
  have hl := List.reverse_injective h'.2
  obtain rfl : m = m' := by simpa using congrArg List.length hl
  exact ⟨rfl, heq_of_eq (funext fun i =>
    congrArg Cube.vertex (congrFun (List.ofFn_injective hl) i))⟩

variable {L : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0}}
  (r : Canon.LinkHomology.SpatialRefinement (toCubeFunctor L) k)

/-- The boxes of a chain, on the correspondence of any composite of the sequence through it. -/
def chainConfig {u w : Fin n → Bool} {m : ℕ} {c : Fin m → Fin n → Bool} (hc : IsChainBetween u c w)
    (f : (⟨u⟩ : Cube n) ⟶ ⟨w⟩) (t : ℕ → I) : BoxMap.Config k (L.map f.toLoc).source :=
  relabel (castHom L (Subsingleton.elim (cubeArrow hc.1.le) f))
    (ofBoxSpace (r.boxes hc fun j => t j))

/-- The boxes of a chain depend only on the sequence through it. -/
theorem chainConfig_congr {u w : Fin n → Bool} {m m' : ℕ} {c : Fin m → Fin n → Bool}
    {c' : Fin m' → Fin n → Bool} (hc : IsChainBetween u c w) (hc' : IsChainBetween u c' w)
    (h : chainPath hc = chainPath hc') (f : (⟨u⟩ : Cube n) ⟶ ⟨w⟩) (t : ℕ → I) :
    chainConfig r hc f t = chainConfig r hc' f t := by
  obtain ⟨rfl, h'⟩ := eq_of_chainPath_eq hc hc' h
  obtain rfl := eq_of_heq h'
  rfl

/-- The boxes of a chain, moved to another composite. -/
theorem relabel_chainConfig {u w : Fin n → Bool} {m : ℕ} {c : Fin m → Fin n → Bool}
    (hc : IsChainBetween u c w) {f f' : (⟨u⟩ : Cube n) ⟶ ⟨w⟩} (h : f = f') (t : ℕ → I) :
    relabel (castHom L h) (chainConfig r hc f t) = chainConfig r hc f' t := by
  subst h
  rfl

/-- The family of boxes on the sequences of non-identity morphisms. -/
noncomputable def family : BoxFamily L k n := fun _ _ p hp t =>
  chainConfig r (exists_chainPath p hp.1 hp.2.1).choose_spec.choose_spec.choose (composePath p) t

/-- The boxes of the sequence through a chain are those of the chain. -/
theorem family_chainPath {u w : Fin n → Bool} {m : ℕ} {c : Fin m → Fin n → Bool}
    (hc : IsChainBetween u c w) (hp : IsChain n (chainPath hc)) (t : ℕ → I) :
    family r (chainPath hc) hp t = chainConfig r hc (composePath (chainPath hc)) t :=
  chainConfig_congr r _ hc (exists_chainPath _ hp.1 hp.2.1).choose_spec.choose_spec.choose_spec.symm
    _ t

/-- Where a parameter is `1` the boxes of a chain are those of the shorter chain. -/
theorem chainConfig_one {u w : Fin n → Bool} {m : ℕ} {c : Fin (m + 1) → Fin n → Bool}
    (hc : IsChainBetween u c w) (i : Fin (m + 1)) (f : (⟨u⟩ : Cube n) ⟶ ⟨w⟩) (t : ℕ → I)
    (ht : t i = 1) : chainConfig r hc f t = chainConfig r (hc.removeNth i) f (skip i t) := by
  have hs : (fun j : Fin (m + 1) => t j) ∘ i.succAbove = fun j : Fin m => skip i t j := by
    funext j
    rw [Function.comp_apply, skip]
    split_ifs with h
    · rw [Fin.succAbove_of_castSucc_lt i j (Fin.lt_def.2 h), Fin.val_castSucc]
    · rw [Fin.succAbove_of_le_castSucc i j (Fin.le_def.2 (not_lt.1 h)), Fin.val_succ]
  have hb : r.boxes hc (fun j => t j) = r.boxes (hc.removeNth i) fun j => skip i t j := by
    rw [← hs]
    exact Canon.LinkHomology.BoxSpace.ext (funext fun a => r.boxes_one hc i (fun j => t j) ht a)
  exact congrArg (fun e => relabel (castHom L (Subsingleton.elim (cubeArrow hc.1.le) f))
    (ofBoxSpace e)) hb

/-- Where a parameter is `0` the boxes of a chain are the composites of those of its two halves. -/
theorem chainConfig_zero {u w : Fin n → Bool} {m : ℕ} {c : Fin m → Fin n → Bool}
    (hc : IsChainBetween u c w) (i : Fin m) (f : (⟨u⟩ : Cube n) ⟶ ⟨c i⟩)
    (g : (⟨c i⟩ : Cube n) ⟶ ⟨w⟩) (fg : (⟨u⟩ : Cube n) ⟶ ⟨w⟩) (h : f ≫ g = fg) (t : ℕ → I)
    (ht : t i = 0) :
    chainConfig r hc fg t = relabel (compHom L f g fg h)
      (boxComp (chainConfig r (hc.after i) g (Burnside.shift (i + 1) t))
        (chainConfig r (hc.before i) f t)) := by
  unfold chainConfig
  rw [relabel_compHom_castHom_left, relabel_compHom_castHom_right,
    ← relabel_castHom_compHom L (cubeArrow (hc.before i).1.le) (cubeArrow (hc.after i).1.le)
      (fg := cubeArrow hc.1.le) (Subsingleton.elim _ _) (Subsingleton.elim _ _)]
  refine congrArg (relabel _) ?_
  have key : ∀ p : (L.map (cubeArrow (hc.before i).1.le).toLoc ≫
      L.map (cubeArrow (hc.after i).1.le).toLoc).carrier,
      (r.boxes hc fun j => t j).box ((compHom L (cubeArrow (hc.before i).1.le)
        (cubeArrow (hc.after i).1.le) (cubeArrow hc.1.le) (Subsingleton.elim _ _)).toEquiv p) =
      ((r.boxes (hc.before i) fun j => t j).box p.1.2).comp
        ((r.boxes (hc.after i) fun j => Burnside.shift (i + 1) t j).box p.1.1) := fun p =>
    r.boxes_zero hc i (fun j => t j) ht p.1.2 p.1.1 p.2.symm
  refine config_ext_of_hom (compHom L (cubeArrow (hc.before i).1.le)
    (cubeArrow (hc.after i).1.le) (cubeArrow hc.1.le) (Subsingleton.elim _ _)) (fun p => ?_)
    fun p => ?_
  · rw [relabel_lower]
    exact congrArg Canon.LinkHomology.Box.lower (key p)
  · rw [relabel_upper]
    exact congrArg Canon.LinkHomology.Box.upper (key p)

/-- The boxes of a chain depend continuously on the parameters. -/
theorem continuous_chainConfig {u w : Fin n → Bool} {m : ℕ} {c : Fin m → Fin n → Bool}
    (hc : IsChainBetween u c w) (f : (⟨u⟩ : Cube n) ⟶ ⟨w⟩) : Continuous (chainConfig r hc f) :=
  (continuous_relabel _).comp (continuous_ofBoxSpace.comp
    ((r.boxes hc).continuous.comp (continuous_pi fun _ => continuous_apply _)))

/-- The family of boxes of a refinement of the span data is coherent. -/
theorem coherent_family : Coherent L k (family r) where
  continuous x y p hp := by
    obtain ⟨m, c, hc, rfl⟩ := exists_chainPath p hp.1 hp.2.1
    rw [show family r (chainPath hc) hp = chainConfig r hc _ from
      funext fun t => family_chainPath r hc hp t]
    exact continuous_chainConfig r hc _
  dep x y p hp t t' h := by
    obtain ⟨m, c, hc, rfl⟩ := exists_chainPath p hp.1 hp.2.1
    rw [length_chainPath] at h
    have ht : (fun j : Fin m => t j) = fun j : Fin m => t' j :=
      funext fun j => h j (Nat.succ_lt_succ j.2)
    rw [family_chainPath, family_chainPath, chainConfig, chainConfig, ht]
  zero x z P hP t e h := by
    obtain ⟨m, c, hc, rfl⟩ := exists_chainPath P hP.1 hP.2.1
    obtain ⟨y, p, q, hp, hq, hpq, ht, rfl⟩ := h
    have hl := congrArg Quiver.Path.length hpq
    rw [length_chainPath, Quiver.Path.length_comp] at hl
    have hp0 := hp.2.1
    have hq0 := hq.2.1
    obtain ⟨i, hi⟩ : ∃ i : Fin m, (i : ℕ) + 1 = p.length := ⟨⟨p.length - 1, by omega⟩, by
      show p.length - 1 + 1 = p.length
      omega⟩
    obtain ⟨rfl, h₁, h₂⟩ := Quiver.Path.eq_of_comp_eq_comp_of_length_eq _ _ p q
      ((chainPath_eq_comp hc i).symm.trans hpq) ((length_chainPath _).trans hi)
    obtain rfl := eq_of_heq h₁
    obtain rfl := eq_of_heq h₂
    rw [family_chainPath, family_chainPath, family_chainPath, length_chainPath]
    refine chainConfig_zero r hc i _ _ _ _ t ?_
    rw [← ht, length_chainPath, Nat.add_sub_cancel]
  one x z P hP t e h := by
    obtain ⟨m, c, hc, rfl⟩ := exists_chainPath P hP.1 hP.2.1
    obtain ⟨a, b, d, p, f, g, q, hP', hpq, ht, rfl⟩ := h
    have hl := congrArg Quiver.Path.length hpq
    simp only [length_chainPath, Quiver.Path.length_comp, Quiver.Path.length_cons,
      Quiver.Path.length_toPath] at hl
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin (m + 1), (i : ℕ) = p.length := ⟨⟨p.length, by omega⟩, rfl⟩
    have hshort : (p.cons (f ≫ g)).comp q = chainPath (hc.removeNth i) := by
      obtain ⟨rfl, h₁, h₂⟩ := Quiver.Path.eq_of_comp_eq_comp_of_length_eq _ _ (p.cons f)
        (g.toPath.comp q) ((chainPath_eq_comp hc i).symm.trans hpq)
        ((length_chainPath _).trans (congrArg (· + 1) hi))
      have hb := pathObjects_chainPath (hc.before i)
      have ha := pathObjects_chainPath (hc.after i)
      rw [eq_of_heq h₁] at hb
      rw [eq_of_heq h₂, pathObjects_comp] at ha
      refine path_eq_of_objects_eq _ _ ?_
      have hp' : pathObjects p =
          (List.ofFn fun j => (⟨(c ∘ Fin.castLE i.isLt.le) j⟩ : Cube n)).reverse :=
        (List.cons_eq_cons.1 hb).2
      rw [pathObjects_chainPath, pathObjects_comp]
      simp only [pathObjects, hp']
      rw [← List.singleton_append (x := d), ← List.append_assoc,
        show pathObjects q ++ [d] = _ from ha]
      rw [show (fun j => (⟨(c ∘ i.succAbove) j⟩ : Cube n)) = (fun j => ⟨c j⟩) ∘ i.succAbove
          from rfl,
        ofFn_succAbove_eq_append, List.reverse_append]
      rfl
    rw [family_chainPath, ← hi, BoxFamily.congr (family r) hshort hP' (hshort ▸ hP'),
      family_chainPath, relabel_castHom_castHom, relabel_chainConfig]
    exact chainConfig_one r hc i _ t (hi ▸ ht)

/-- Two refinements of span data with the same boxes are equal. -/
theorem refinement_ext {F : Canon.LinkHomology.BurnsideCubeFunctor n}
    {r r' : Canon.LinkHomology.SpatialRefinement F k}
    (h : ∀ {u w : Fin n → Bool} {m : ℕ} {c : Fin m → Fin n → Bool} (hc : IsChainBetween u c w)
      (t : Fin m → I), r.boxes hc t = r'.boxes hc t) : r = r' := by
  obtain ⟨b, _, _⟩ := r
  obtain ⟨b', _, _⟩ := r'
  have hb : @b = @b' := by
    funext u w m c hc
    exact ContinuousMap.ext fun t => h hc t
  subst hb
  rfl

/-- The sequence through a chain has no identity. -/
theorem isChain_chainPath {u w : Fin n → Bool} {m : ℕ} {c : Fin m → Fin n → Bool}
    (hc : IsChainBetween u c w) : IsChain n (chainPath hc) := by
  have hno : NoIdentity (chainPath hc) := by
    refine SpatialRefinement.noIdentity_of_nodup _ ?_
    rw [pathObjects_chainPath, List.cons_append, List.nodup_cons, List.nodup_append]
    refine ⟨fun h => ?_, List.nodup_reverse.2 (List.nodup_ofFn.2 fun i j h => ?_),
      List.nodup_singleton _, fun a ha b hb => ?_⟩
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨i, hi⟩ := List.mem_ofFn.1 (List.mem_reverse.1 h)
        exact (hc.2.2.1 i).ne' (congrArg Cube.vertex hi)
      · exact hc.1.ne (congrArg Cube.vertex (List.mem_singleton.1 h))
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact (hc.2.2.2 i j hl).ne (congrArg Cube.vertex h).symm
      · exact (hc.2.2.2 j i hl).ne (congrArg Cube.vertex h)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 ha)
      rw [List.mem_singleton.1 hb]
      exact fun h => (hc.2.1 i).ne (congrArg Cube.vertex h)
  exact ⟨hno, by rw [length_chainPath]; omega, chainLengthLE_cube n _ hno⟩

/-- Every spatial refinement of the span data of a lax functor on the cube is that of an official
spatial refinement of the functor. -/
theorem exists_toCubeRefinement_eq (r : Canon.LinkHomology.SpatialRefinement (toCubeFunctor L) k) :
    ∃ R : SpatialRefinement L k, R.toCubeRefinement = r := by
  obtain ⟨D, B, hmap, hB, hnil, h0, h1, hfirst, hmiddle, hlast⟩ :=
    exists_diagram_boxes_of_coherent_all (chainLengthLE_cube n) (coherent_family r)
  refine ⟨⟨D, B, fun p t a => hmap p t a, fun x t => hnil x t, fun p f g q t ht => h0 p f g q t ht,
    fun p f g q t ht => h1 p f g q t ht, fun q t => hfirst q t,
    fun p q t hp hq => hmiddle p q t hp hq, fun p t => hlast p t⟩,
    refinement_ext fun {u w m c} hc t => ?_⟩
  let T : ℕ → I := fun j => if h : j < m then t ⟨j, h⟩ else 1
  have hT : ∀ j : Fin m, T j = t j := fun j => dif_pos j.2
  have h := (hB (chainPath hc) (isChain_chainPath hc) T).trans
    (family_chainPath r hc (isChain_chainPath hc) T)
  have hb : (B (chainPath hc) fun j => t ⟨j, by have := j.2; have := length_chainPath hc; omega⟩) =
      chainConfig r hc (composePath (chainPath hc)) T :=
    (congrArg (B (chainPath hc)) (funext fun j => (hT ⟨j, _⟩).symm)).trans h
  have hr : r.boxes hc (fun j => T j) = r.boxes hc t := congrArg (r.boxes hc) (funext hT)
  show boxSpaceOfConfig (relabel (castHom L (Subsingleton.elim _ (cubeArrow hc.1.le)))
    (B (chainPath hc) _)) = _
  rw [hb, relabel_chainConfig, chainConfig, hr]
  rfl

/-- Official spatial refinements with the same refinement of the span data are equal. -/
theorem injective_toCubeRefinement : Function.Injective
    (SpatialRefinement.toCubeRefinement (F := L) (k := k)) := fun R R' h => by
  refine Refinements.eq_of_boxes_eq fun x y p hp h0 t => ?_
  obtain ⟨m, c, hc, rfl⟩ := exists_chainPath p hp h0
  have h' : R.cubeBoxes hc (fun j : Fin m => t j) = R'.cubeBoxes hc fun j : Fin m => t j :=
    congrArg (fun r : Canon.LinkHomology.SpatialRefinement (toCubeFunctor L) k =>
      ofBoxSpace (r.boxes hc fun j : Fin m => t j)) h
  have h'' := congrArg (relabel (castHom L (Subsingleton.elim (cubeArrow hc.1.le)
    (composePath (chainPath hc))))) h'
  rw [SpatialRefinement.cubeBoxes, SpatialRefinement.cubeBoxes, relabel_castHom_castHom,
    relabel_castHom_castHom] at h''
  exact h''

/-- **Spatial refinements on the cube.** The official spatial refinements of a lax functor on the
cube correspond one to one to the spatial refinements of its span data. -/
theorem bijective_toCubeRefinement : Function.Bijective
    (SpatialRefinement.toCubeRefinement (F := L) (k := k)) :=
  ⟨injective_toCubeRefinement, exists_toCubeRefinement_eq⟩

end Published3.Links.CubeRefinements
