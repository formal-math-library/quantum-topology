import Canon.Bridge.Proofs.LinkHomology.Refinement
import Canon.Lemmas.HomotopyCoherent.Chain
import Canon.Other.Proofs.LinkHomology.Spectrum.HomotopyColimit

/-!
# Homotopy coherent diagrams over a partially ordered set

The proofs about the Khovanov homotopy type use homotopy coherent diagrams over partially ordered
sets, given by their maps on strictly decreasing chains,
`Canon.LinkHomology.HomotopyCoherentDiagram`.  Officially a homotopy coherent diagram is defined on
a category and gives maps for all sequences of composable morphisms, `HomotopyCoherentDiagram`.  On
the category of a partially ordered set the two notions agree.

## Main definitions

* `Published2.Links.CoherentDiagram.chainPath`: the sequence of morphisms through a chain.
* `Published2.Links.CoherentDiagram.toProofs`: the diagram of the proofs of an official diagram.

## Main result

* `Published2.Links.CoherentDiagram.existsUnique_toProofs_eq`: every diagram of the proofs comes
  from exactly one official diagram.
-/

namespace Published2.Links.CoherentDiagram

open CategoryTheory OrderDual Burnside
open Canon.LinkHomology (IsChainBetween)
open _root_.HomotopyCoherentDiagram
open scoped unitInterval

variable {P : Type} [PartialOrder P]

section Chains

variable {x y : P} {m : ℕ} {c : Fin m → P}

/-- The sequence of morphisms through the elements of a chain. -/
def chainPath (hc : IsChainBetween x c y) : Quiver.Path (toDual x) (toDual y) :=
  pathThrough (fun i => toDual (c i)) (fun i j h => homOfLE (hc.2.2.2 i j h).le)
    (fun i => homOfLE (hc.2.1 i).le) (fun i => homOfLE (hc.2.2.1 i).le) (homOfLE hc.1.le)

/-- The sequence through a chain has one morphism more than the chain has inner elements. -/
theorem length_chainPath (hc : IsChainBetween x c y) : (chainPath hc).length = m + 1 :=
  length_pathThrough _ _ _ _ _

/-- The objects of the sequence through a chain. -/
theorem pathObjects_chainPath (hc : IsChainBetween x c y) :
    pathObjects (chainPath hc) = toDual y :: (List.ofFn fun i => toDual (c i)).reverse :=
  pathObjects_pathThrough _ _ _ _ _

/-- The sequence through a chain is the sequence up to one of its elements followed by the sequence
from there on. -/
theorem chainPath_eq_comp (hc : IsChainBetween x c y) (i : Fin m) :
    chainPath hc = (chainPath (hc.before i)).comp (chainPath (hc.after i)) := by
  refine path_eq_of_objects_eq _ _ ?_
  rw [pathObjects_comp, pathObjects_chainPath, pathObjects_chainPath, pathObjects_chainPath,
    ofFn_eq_before_append_after (fun j => toDual (c j)) i, List.reverse_append,
    List.reverse_cons]
  simp only [List.cons_append, List.append_assoc, List.nil_append, Function.comp_def]

/-- The sequence through a chain without one of its elements is obtained by composing the two
morphisms at this element. -/
theorem chainPath_removeNth {c : Fin (m + 1) → P} (hc : IsChainBetween x c y) (i : Fin (m + 1))
    {u v : Pᵒᵈ} {p : Quiver.Path (toDual x) u} {f : u ⟶ toDual (c i)} {g : toDual (c i) ⟶ v}
    {q : Quiver.Path v (toDual y)} (hp : chainPath (hc.before i) = p.cons f)
    (hq : chainPath (hc.after i) = g.toPath.comp q) :
    chainPath (hc.removeNth i) = (p.cons (f ≫ g)).comp q := by
  refine path_eq_of_objects_eq _ _ ?_
  have hb := pathObjects_chainPath (hc.before i)
  have ha := pathObjects_chainPath (hc.after i)
  rw [hp] at hb
  rw [hq, pathObjects_comp] at ha
  have hp' : pathObjects p = (List.ofFn fun j => toDual ((c ∘ Fin.castLE i.isLt.le) j)).reverse :=
    (List.cons_eq_cons.1 hb).2
  rw [pathObjects_chainPath, pathObjects_comp]
  simp only [pathObjects, hp']
  rw [← List.singleton_append (x := v), ← List.append_assoc,
    show pathObjects q ++ [v] = _ from ha]
  rw [show (fun j => toDual ((c ∘ i.succAbove) j)) = (fun j => toDual (c j)) ∘ i.succAbove from rfl,
    ofFn_succAbove_eq_append, List.reverse_append]
  rfl

/-- A chain is determined by the sequence through it. -/
theorem chain_eq_of_chainPath_eq {m' : ℕ} {c' : Fin m' → P} (hc : IsChainBetween x c y)
    (hc' : IsChainBetween x c' y) (h : chainPath hc = chainPath hc') :
    (⟨m, c⟩ : Σ m, Fin m → P) = ⟨m', c'⟩ := by
  have h' := congrArg pathObjects h
  rw [pathObjects_chainPath, pathObjects_chainPath] at h'
  exact List.ofFn_inj'.1 (List.reverse_injective (List.cons_eq_cons.1 h').2)

/-- The morphisms of a chain are no identities. -/
theorem noIdentity_chainPath (hc : IsChainBetween x c y) : NoIdentity (chainPath hc) := by
  induction m generalizing y with
  | zero => exact (noIdentity_toPath _).2 fun h => (hc.1.ne (toDual_inj.1 h).symm).elim
  | succ m ih =>
    exact (noIdentity_cons _ _).2 ⟨ih (hc.before (Fin.last m)), fun h =>
      ((hc.2.2.1 (Fin.last m)).ne (toDual_inj.1 h).symm).elim⟩

/-- A sequence of at least one morphism, none of which is an identity, is the sequence through a
chain. -/
theorem exists_chainPath_eq {y : Pᵒᵈ} (p : Quiver.Path (toDual x) y) (hp : NoIdentity p)
    (h : p.length ≠ 0) :
    ∃ (m : ℕ) (c : Fin m → P) (hc : IsChainBetween x c (ofDual y)), chainPath hc = p := by
  induction p with
  | nil => exact absurd rfl h
  | @cons z y p f ih =>
    obtain ⟨hp, hf⟩ := (noIdentity_cons _ _).1 hp
    have hzy : ofDual y < ofDual z := ofDual_lt_ofDual.2 (lt_of_hom_of_ne_eqToHom f hf)
    by_cases h0 : p.length = 0
    · obtain rfl := Quiver.Path.eq_of_length_zero p h0
      obtain rfl := Quiver.Path.eq_nil_of_length_zero p h0
      exact ⟨0, Fin.elim0, ⟨hzy, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
        path_eq_of_objects_eq _ _ rfl⟩
    · obtain ⟨m, c, hc, rfl⟩ := ih hp h0
      have hc' : IsChainBetween x (Fin.snoc (α := fun _ => P) c (ofDual z)) (ofDual y) := by
        refine ⟨hzy.trans hc.1, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
        · induction i using Fin.lastCases with
          | last => simpa using hc.1
          | cast i => simpa using hc.2.1 i
        · induction i using Fin.lastCases with
          | last => simpa using hzy
          | cast i => simpa using hzy.trans (hc.2.2.1 i)
        · induction i using Fin.lastCases with
          | last => exact absurd hij (Fin.le_last j).not_gt
          | cast i =>
            induction j using Fin.lastCases with
            | last => simpa using hc.2.2.1 i
            | cast j => simpa using hc.2.2.2 i j hij
      refine ⟨m + 1, _, hc', path_eq_of_objects_eq _ _ ((pathObjects_chainPath hc').trans ?_)⟩
      refine congrArg (y :: ·) (Eq.trans ?_ (pathObjects_chainPath hc).symm)
      rw [List.ofFn_succ_last]
      simp

end Chains

section ToProofs

/-- Leaving out one member of a sequence of parameters. -/
theorem skip_apply {m : ℕ} (i : Fin (m + 1)) (t : ℕ → I) (j : Fin m) :
    skip i t j = t (i.succAbove j) := by
  by_cases h : (j : ℕ) < i
  · rw [skip_of_lt _ h, Fin.succAbove_of_castSucc_lt i j (Fin.lt_def.2 h)]
    rfl
  · rw [skip_of_le _ (not_lt.1 h), Fin.succAbove_of_le_castSucc i j (Fin.le_def.2 (not_lt.1 h))]
    rfl

/-- Finitely many parameters, as parameters of another finite sequence. -/
theorem continuous_restrict_extendSeq {m n : ℕ} :
    Continuous fun (t : Fin m → I) (j : Fin n) => extendSeq t j :=
  continuous_pi fun j => (continuous_apply (j : ℕ)).comp continuous_extendSeq

variable {X : Pᵒᵈ → Type} [∀ c, TopologicalSpace (X c)] {base : ∀ c, X c}

/-- The diagram of the proofs of an official homotopy coherent diagram on the category of a
partially ordered set: the map of a chain is that of the sequence of morphisms through it. -/
noncomputable def toProofs (G : _root_.HomotopyCoherentDiagram X base) :
    Canon.LinkHomology.HomotopyCoherentDiagram P where
  space x := X (toDual x)
  topologicalSpace x := inferInstance
  base x := base (toDual x)
  map hc := (G.map (chainPath hc)).comp
    ⟨fun q => (fun j => extendSeq q.1 j, q.2),
      (continuous_restrict_extendSeq.comp continuous_fst).prodMk continuous_snd⟩
  map_base hc t := G.map_base _ _
  map_one {x y m c} hc i t ht a := by
    obtain ⟨u, p, f, hp⟩ := exists_eq_cons (chainPath (hc.before i))
      (by rw [length_chainPath]; omega)
    obtain ⟨v, g, q, hq⟩ := exists_eq_toPath_comp (chainPath (hc.after i))
      (by rw [length_chainPath]; omega)
    have hpi : p.length = i := by
      have := length_chainPath (hc.before i)
      rw [hp, Quiver.Path.length_cons] at this
      omega
    refine (G.map_congr_of_eq ((chainPath_eq_comp hc i).trans (by rw [hp, hq]))
      (fun _ _ => rfl) rfl).trans ((G.map_one p f g q (extendSeq t) a ?_).trans
        (G.map_congr_of_eq (t' := extendSeq (t ∘ i.succAbove))
          (chainPath_removeNth hc i hp hq).symm (fun j hj => ?_) rfl))
    · rw [hpi, extendSeq_of_lt _ i.isLt]
      exact ht
    · have hj' : j < m := by
        rw [← chainPath_removeNth hc i hp hq, length_chainPath] at hj
        omega
      rw [hpi, extendSeq_of_lt _ hj']
      exact (skip_apply i (extendSeq t) ⟨j, hj'⟩).trans (extendSeq_of_lt t (Fin.isLt _))
  map_zero {x y m c} hc i t ht a := by
    refine (G.map_congr_of_eq (chainPath_eq_comp hc i) (fun _ _ => rfl) rfl).trans
      ((G.map_zero (chainPath (hc.before i)) (chainPath (hc.after i)) (extendSeq t) a ?_).trans
        (G.map_congr_of_eq (t := fun j => extendSeq t ((chainPath (hc.before i)).length + j))
          (t' := extendSeq fun j : Fin (m - (i + 1)) => t ⟨i + 1 + j, by omega⟩) rfl
          (fun j hj => ?_) (G.map_congr_of_eq (t' := extendSeq (t ∘ Fin.castLE i.isLt.le)) rfl
            (fun j hj => ?_) rfl)))
    · rw [length_chainPath, Nat.add_sub_cancel, extendSeq_of_lt _ i.isLt]
      exact ht
    · rw [length_chainPath] at hj ⊢
      rw [extendSeq_of_lt _ (by omega), extendSeq_of_lt _ (by omega)]
    · rw [length_chainPath] at hj
      rw [extendSeq_of_lt _ (by omega), extendSeq_of_lt _ (by omega)]
      rfl

end ToProofs

section OfProofs

/-- If a sequence is decomposed in two ways with first parts of the same length, the two first parts
end at the same object. -/
theorem eq_of_comp_eq {C : Type*} [Category C] {x y y' z : C} {p : Quiver.Path x y}
    {q : Quiver.Path y z} {p' : Quiver.Path x y'} {q' : Quiver.Path y' z}
    (h : p.comp q = p'.comp q') (hl : p.length = p'.length) : y = y' := by
  have h' := congrArg pathObjects h
  rw [pathObjects_comp, pathObjects_comp] at h'
  have h'' := List.append_inj_right' h' (by rw [length_pathObjects, length_pathObjects, hl])
  exact (head?_pathObjects p).symm.trans
    ((congrArg (fun l : List C => l.head?.getD x) h'').trans (head?_pathObjects p'))

variable (D : Canon.LinkHomology.HomotopyCoherentDiagram P)

/-- The maps of a diagram of the proofs, for the sequences of morphisms without identities. -/
noncomputable def chainMap : ∀ ⦃x y : Pᵒᵈ⦄ (p : Quiver.Path x y), NoIdentity p →
    C((Fin (p.length - 1) → I) × D.space (ofDual x), D.space (ofDual y))
  | _, _, .nil, _ => ⟨Prod.snd, continuous_snd⟩
  | x, _, .cons p f, hp =>
    have h := exists_chainPath_eq (x := ofDual x) (p.cons f) hp (Nat.succ_ne_zero _)
    (D.map h.choose_spec.choose_spec.choose).comp
      ⟨fun q => (fun j => extendSeq q.1 j, q.2),
        (continuous_restrict_extendSeq.comp continuous_fst).prodMk continuous_snd⟩

/-- The map of the sequence through a chain is that of the chain. -/
theorem chainMap_of_chainPath_eq {x y : Pᵒᵈ} {m : ℕ} {c : Fin m → P}
    (hc : IsChainBetween (ofDual x) c (ofDual y)) {p : Quiver.Path x y} (hp : NoIdentity p)
    (h : chainPath hc = p) (t : ℕ → I) (a : D.space (ofDual x)) :
    chainMap D p hp (fun j => t j, a) = D.map hc (fun j => t j, a) := by
  have hlen : p.length = m + 1 := h ▸ length_chainPath hc
  cases p with
  | nil => exact absurd hlen (Nat.succ_ne_zero m).symm
  | @cons z _ p f =>
    have hex := exists_chainPath_eq (x := ofDual x) (p.cons f) hp (Nat.succ_ne_zero _)
    have key : ∀ (m' : ℕ) (c' : Fin m' → P) (hc' : IsChainBetween (ofDual x) c' (ofDual y)),
        chainPath hc' = p.cons f →
          D.map hc' (fun j => extendSeq (fun j : Fin p.length => t j) j, a) =
            D.map hc (fun j => t j, a) := by
      intro m' c' hc' h'
      obtain ⟨rfl, h''⟩ := Sigma.mk.inj (chain_eq_of_chainPath_eq hc' hc (h'.trans h.symm))
      obtain rfl := eq_of_heq h''
      refine congrArg (fun s => D.map hc (s, a)) (funext fun j => extendSeq_restrict t ?_)
      have := j.2
      rw [Quiver.Path.length_cons] at hlen
      omega
    exact key _ _ hex.choose_spec.choose_spec.choose hex.choose_spec.choose_spec.choose_spec

/-- Where the parameter between two sequences is `0`, the map is a composite. -/
theorem chainMap_comp {x y z : Pᵒᵈ} (p : Quiver.Path x y) (q : Quiver.Path y z)
    (hp : NoIdentity p) (hq : NoIdentity q) (hpq : NoIdentity (p.comp q)) (t : ℕ → I)
    (a : D.space (ofDual x)) (hp0 : 0 < p.length) (hq0 : 0 < q.length)
    (ht : t (p.length - 1) = 0) :
    chainMap D (p.comp q) hpq (fun j => t j, a) =
      chainMap D q hq (fun j => t (p.length + j), chainMap D p hp (fun j => t j, a)) := by
  have hpq0 : (p.comp q).length = p.length + q.length := Quiver.Path.length_comp p q
  obtain ⟨m, c, hc, h⟩ := exists_chainPath_eq (x := ofDual x) (p.comp q) hpq
    (hpq0.trans_ne (by omega))
  have hm : m + 1 = p.length + q.length :=
    (length_chainPath hc).symm.trans ((congrArg Quiver.Path.length h).trans hpq0)
  obtain ⟨i, hi⟩ : ∃ i : Fin m, (i : ℕ) + 1 = p.length :=
    ⟨⟨p.length - 1, by omega⟩, Nat.sub_add_cancel hp0⟩
  have hlen : (chainPath (hc.before i)).length = p.length :=
    (length_chainPath (hc.before i)).trans hi
  have h' := (chainPath_eq_comp hc i).symm.trans h
  obtain rfl : toDual (c i) = y := eq_of_comp_eq h' hlen
  obtain ⟨h₁, h₂⟩ := (Quiver.Path.comp_inj' hlen).1 h'
  rw [← hi] at ht
  refine (chainMap_of_chainPath_eq D hc hpq h t a).trans ((D.map_zero hc i _ ht a).trans
    (Eq.trans ?_ (chainMap_of_chainPath_eq D (hc.after i) hq h₂
      (fun j => t (p.length + j)) _).symm))
  exact congrArg₂ (fun s b => D.map (hc.after i) (s, b))
    (funext fun j => congrArg (fun k => t (k + j)) hi)
    (chainMap_of_chainPath_eq D (hc.before i) hp h₁ t a).symm

/-- Where the parameter between two morphisms is `1`, they may be composed. -/
theorem chainMap_contract {w x y z z' : Pᵒᵈ} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
    (q : Quiver.Path z z') (h : NoIdentity ((p.cons f).comp (g.toPath.comp q)))
    (h' : NoIdentity ((p.cons (f ≫ g)).comp q)) (t : ℕ → I) (a : D.space (ofDual w))
    (ht : t p.length = 1) :
    chainMap D ((p.cons f).comp (g.toPath.comp q)) h (fun j => t j, a) =
      chainMap D ((p.cons (f ≫ g)).comp q) h' (fun j => skip p.length t j, a) := by
  have hlen : ((p.cons f).comp (g.toPath.comp q)).length = p.length + q.length + 2 := by
    rw [Quiver.Path.length_comp, Quiver.Path.length_comp, Quiver.Path.length_cons,
      Quiver.Path.length_toPath]
    omega
  obtain ⟨m, c, hc, hpq⟩ := exists_chainPath_eq (x := ofDual w) _ h (hlen.trans_ne (by omega))
  have hm : m + 1 = p.length + q.length + 2 :=
    (length_chainPath hc).symm.trans ((congrArg Quiver.Path.length hpq).trans hlen)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  obtain ⟨i, hi⟩ : ∃ i : Fin (m + 1), (i : ℕ) = p.length := ⟨⟨p.length, by omega⟩, rfl⟩
  have hlen' : (chainPath (hc.before i)).length = (p.cons f).length :=
    (length_chainPath (hc.before i)).trans (congrArg (· + 1) hi)
  have hpq' := (chainPath_eq_comp hc i).symm.trans hpq
  obtain rfl : toDual (c i) = y := eq_of_comp_eq hpq' hlen'
  obtain ⟨h₁, h₂⟩ := (Quiver.Path.comp_inj' hlen').1 hpq'
  rw [← hi] at ht
  refine (chainMap_of_chainPath_eq D hc h hpq t a).trans ((D.map_one hc i _ ht a).trans ?_)
  refine Eq.trans ?_ (chainMap_of_chainPath_eq D (hc.removeNth i) h'
    (chainPath_removeNth hc i h₁ h₂) (skip p.length t) a).symm
  rw [← hi]
  exact congrArg (fun s => D.map (hc.removeNth i) (s, a)) (funext fun j => (skip_apply i t j).symm)

/-- If a parameter is `1`, multiplying it with the next one is leaving it out. -/
theorem merge_eq_skip {i : ℕ} {t : ℕ → I} (h : t i = 1) : merge i t = skip i t := by
  funext j
  rcases lt_trichotomy j i with hj | rfl | hj
  · rw [merge_of_lt _ hj, skip_of_lt _ hj]
  · rw [merge_self, skip_of_le _ le_rfl, h, one_mul]
  · rw [merge_of_gt _ hj, skip_of_le _ hj.le]

/-- If a parameter is `1`, multiplying it with the one before is leaving it out. -/
theorem merge_eq_skip_succ {i : ℕ} {t : ℕ → I} (h : t (i + 1) = 1) :
    merge i t = skip (i + 1) t := by
  funext j
  rcases lt_trichotomy j i with hj | rfl | hj
  · rw [merge_of_lt _ hj, skip_of_lt _ (by omega)]
  · rw [merge_self, skip_of_lt _ (Nat.lt_succ_self _), h, mul_one]
  · rw [merge_of_gt _ hj, skip_of_le _ hj]

/-- Where a parameter is `1`, the two morphisms next to it may be composed, also if there are
identities in the sequence. -/
theorem ofNoIdentityMap_contract {w x y z z' : Pᵒᵈ} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
    (q : Quiver.Path z z') (t : ℕ → I) (a : D.space (ofDual w)) (ht : t p.length = 1) :
    ofNoIdentityMap (chainMap D) ((p.cons f).comp (g.toPath.comp q)) (fun j => t j, a) =
      ofNoIdentityMap (chainMap D) ((p.cons (f ≫ g)).comp q)
        (fun j => skip p.length t j, a) := by
  by_cases hf : IsIdentity f
  · obtain ⟨h, rfl⟩ := hf
    subst h
    rw [eqToHom_refl, Category.id_comp]
    by_cases hp : p.length = 0
    · obtain rfl := Quiver.Path.eq_of_length_zero p hp
      obtain rfl := Quiver.Path.eq_nil_of_length_zero p hp
      exact ofNoIdentityMap_id_first (chainMap D) (g.toPath.comp q) t a
    · rw [show (p.cons (𝟙 x)).comp (g.toPath.comp q) = p.comp ((𝟙 x : x ⟶ x).toPath.comp
          (g.toPath.comp q)) from Quiver.Path.comp_assoc p (𝟙 x : x ⟶ x).toPath _,
        show (p.cons g).comp q = p.comp (g.toPath.comp q) from Quiver.Path.comp_assoc p g.toPath q,
        ofNoIdentityMap_id_middle (chainMap D) p (g.toPath.comp q) t a hp]
      rw [merge_eq_skip_succ (i := p.length - 1) (by rwa [Nat.sub_add_cancel (by omega)]),
        Nat.sub_add_cancel (by omega)]
  · by_cases hg : IsIdentity g
    · obtain ⟨h, rfl⟩ := hg
      subst h
      rw [eqToHom_refl, Category.comp_id,
        ofNoIdentityMap_id_middle (chainMap D) (p.cons f) q t a (Nat.succ_ne_zero _),
        Quiver.Path.length_cons, Nat.add_sub_cancel, merge_eq_skip ht]
    · have hfg : ¬ IsIdentity (f ≫ g) := fun ⟨h, _⟩ =>
        ((lt_of_hom_of_ne_eqToHom f ((not_isIdentity_iff f).1 hf)).trans
          (lt_of_hom_of_ne_eqToHom g ((not_isIdentity_iff g).1 hg))).ne h
      obtain ⟨hpar, hpar1, -⟩ := par_pend_contract t p hf hg hfg ht q
      rw [show (p.cons f).comp (g.toPath.comp q) = ((p.cons f).cons g).comp q from
        (Quiver.Path.comp_assoc (p.cons f) g.toPath q).symm, ofNoIdentityMap_apply,
        ofNoIdentityMap_apply _ _ (skip p.length t)]
      have hred : red (((p.cons f).cons g).comp q) =
          ((red p).cons f).comp (g.toPath.comp (red q)) := by
        rw [red_comp, red_cons_of_not _ hg, red_cons_of_not _ hf]
        exact Quiver.Path.comp_assoc ((red p).cons f) g.toPath (red q)
      have hred' : red ((p.cons (f ≫ g)).comp q) = ((red p).cons (f ≫ g)).comp (red q) := by
        rw [red_comp, red_cons_of_not _ hfg]
      have h := hred ▸ noIdentity_red (((p.cons f).cons g).comp q)
      have h' := hred' ▸ noIdentity_red ((p.cons (f ≫ g)).comp q)
      refine (map_congr (chainMap D) _ h hred _ _ (fun _ _ => rfl) a).trans
        ((chainMap_contract D (red p) f g (red q) h h' _ a hpar1).trans
          (map_congr (chainMap D) h' _ hred'.symm _ _ (fun l hl => (hpar l ?_).symm) a))
      rwa [Quiver.Path.length_comp, Quiver.Path.length_cons] at hl

/-- The map of a sequence without identities preserves the base point. -/
theorem chainMap_base : ∀ ⦃x y : Pᵒᵈ⦄ (p : Quiver.Path x y) (hp : NoIdentity p)
    (t : Fin (p.length - 1) → I), chainMap D p hp (t, D.base (ofDual x)) = D.base (ofDual y)
  | _, _, .nil, _, _ => rfl
  | _, _, .cons _ _, _, _ => D.map_base _ _

/-- The official homotopy coherent diagram of a diagram of the proofs. -/
noncomputable def ofProofs : _root_.HomotopyCoherentDiagram
    (fun x : Pᵒᵈ => D.space (ofDual x)) fun x => D.base (ofDual x) where
  map p := ofNoIdentityMap (chainMap D) p
  map_base p _ := chainMap_base D (red p) (noIdentity_red p) _
  map_nil _ _ _ := rfl
  map_zero p q t a ht := ofNoIdentityMap_zero (chainMap D) (fun _ _ _ _ => rfl)
    (fun _ _ _ p q hp hq hpq => chainMap_comp D p q hp hq hpq) p q t a ht
  map_one p f g q t a ht := ofNoIdentityMap_contract D p f g q t a ht
  map_id_first q t a := ofNoIdentityMap_id_first (chainMap D) q t a
  map_id_middle p q t a hp _ := ofNoIdentityMap_id_middle (chainMap D) p q t a hp
  map_id_last p t a := ofNoIdentityMap_id_last (chainMap D) p t a

/-- The official diagram of a diagram of the proofs gives this diagram back. -/
theorem toProofs_ofProofs : toProofs (ofProofs D) = D := by
  have key : ∀ {x y : P} {m : ℕ} {c : Fin m → P} (hc : IsChainBetween x c y),
      (toProofs (ofProofs D)).map hc = D.map hc := by
    intro x y m c hc
    refine ContinuousMap.ext fun ⟨t, a⟩ => ?_
    have hp := noIdentity_chainPath hc
    refine (ofNoIdentityMap_apply (chainMap D) (chainPath hc) (extendSeq t) a).trans
      ((map_congr (chainMap D) _ hp (red_of_noIdentity hp) _ (extendSeq t) (fun l hl => ?_) a).trans
        ((chainMap_of_chainPath_eq D (x := toDual x) (y := toDual y) hc hp rfl (extendSeq t)
          a).trans (congrArg (fun s => D.map hc (s, a)) (funext fun j => extendSeq_of_lt t j.2))))
    exact par_of_noIdentity (extendSeq t) hp (by rwa [red_of_noIdentity hp] at hl)
  have key' : @Canon.LinkHomology.HomotopyCoherentDiagram.map P _ (toProofs (ofProofs D)) =
      @Canon.LinkHomology.HomotopyCoherentDiagram.map P _ D := by
    funext x y m c hc
    exact key hc
  cases D
  exact (Canon.LinkHomology.HomotopyCoherentDiagram.mk.injEq ..).mpr
    ⟨rfl, HEq.rfl, HEq.rfl, heq_of_eq key'⟩

end OfProofs

/-- An official diagram is determined by the diagram of the proofs. -/
theorem toProofs_injective {X : Pᵒᵈ → Type} [∀ c, TopologicalSpace (X c)] {base : ∀ c, X c} :
    Function.Injective (toProofs : _root_.HomotopyCoherentDiagram X base → _) := by
  intro G G' h
  have h' := eq_of_heq (Canon.LinkHomology.HomotopyCoherentDiagram.mk.inj h).2.2.2
  have key : ∀ {x y : Pᵒᵈ} (p : Quiver.Path x y), NoIdentity p → G.map p = G'.map p := by
    intro x y p hp
    refine ContinuousMap.ext fun ⟨s, a⟩ => ?_
    obtain ⟨t, rfl⟩ := exists_eq_restrict s
    by_cases h0 : p.length = 0
    · obtain rfl := Quiver.Path.eq_of_length_zero p h0
      obtain rfl := Quiver.Path.eq_nil_of_length_zero p h0
      exact (G.map_nil x _ a).trans (G'.map_nil x _ a).symm
    · obtain ⟨m, c, hc, rfl⟩ := exists_chainPath_eq (x := ofDual x) p hp h0
      have hlen : (chainPath hc).length = m + 1 := length_chainPath hc
      have ht : ∀ j, j + 1 < (chainPath hc).length → t j = extendSeq (fun j : Fin m => t j) j :=
        fun j hj => (extendSeq_restrict t (by omega)).symm
      refine (G.map_congr_of_eq rfl ht rfl).trans (Eq.trans ?_ (G'.map_congr_of_eq rfl ht rfl).symm)
      exact congrArg (fun F : ∀ {x y : P} {m : ℕ} {c : Fin m → P}, IsChainBetween x c y →
        C((Fin m → I) × X (toDual x), X (toDual y)) => F hc (fun j => t j, a)) h'
  have hmap : @HomotopyCoherentDiagram.map _ _ _ _ _ G =
      @HomotopyCoherentDiagram.map _ _ _ _ _ G' := by
    funext x y p
    exact map_eq_of_noIdentity G G' key p
  cases G
  cases G'
  congr

/-- **Every diagram of the proofs comes from exactly one official homotopy coherent diagram** on the
category of the partially ordered set. -/
theorem existsUnique_toProofs_eq (D : Canon.LinkHomology.HomotopyCoherentDiagram P) :
    ∃! G : _root_.HomotopyCoherentDiagram (fun x : Pᵒᵈ => D.space (ofDual x))
      (fun x => D.base (ofDual x)), toProofs G = D :=
  ⟨ofProofs D, toProofs_ofProofs D, fun _ h =>
    toProofs_injective (h.trans (toProofs_ofProofs D).symm)⟩

end Published2.Links.CoherentDiagram
