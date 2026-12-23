import Canon.Lemmas.Links3.Proofs.LinkHomology.BoxSpaces
import Canon.Lemmas.Links3.Proofs.LinkHomology.ChainSequences
import Canon.Lemmas.Links3.Proofs.LinkHomology.Diagrams
import Canon.Lemmas.Links3.Proofs.LinkHomology.RefinementExt

/-!
# Spatial refinements of diagrams in the Burnside category

A spatial refinement of span data on a category (`Canon.LinkHomology.BurnsideFunctor`) assigns boxes
to chains of non-identity morphisms; the official `Burnside.SpatialRefinement` of a lax functor
assigns them to all sequences of composable morphisms, identities included. When the chains have
bounded length, the refinements of a lax functor and of its span data correspond one to one.

## Main results

* `Published3.Links.DiagramRefinements.toDiagramRefinement`: the refinement of the span data.
* `Published3.Links.DiagramRefinements.bijective_toDiagramRefinement`: the correspondence.
-/

open CategoryTheory Bicategory Burnside HomotopyCoherentDiagram
open Canon.LinkHomology (MorphismChain HasNoIdentityComposites)
open Published3.Links.LittleBoxes Published3.Links.ChainSequences Published3.Links.Diagrams
open scoped unitInterval

universe v u

namespace Published3.Links.DiagramRefinements

variable {C : Type u} [Category.{v} C]
  {L : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{0}} {k : ℕ}

section

variable (R : SpatialRefinement L k) {x y : C} {f : x ⟶ y} {m : ℕ}

/-- The boxes of equal sequences at parameters that agree, moved to one correspondence, are equal.
-/
theorem relabel_boxes_congr {p p' : Quiver.Path x y} (hp : p = p') (h : composePath p = f)
    (h' : composePath p' = f) (s : Fin (p.length - 1) → I) (s' : Fin (p'.length - 1) → I)
    (hs : ∀ (j : Fin (p.length - 1)) (j' : Fin (p'.length - 1)), (j : ℕ) = j' → s j = s' j') :
    relabel (castHom L h) (R.boxes p s) = relabel (castHom L h') (R.boxes p' s') := by
  subst hp
  exact congrArg (fun r => relabel (castHom L h) (R.boxes p r)) (funext fun j => hs j j rfl)

/-- The boxes of the sequence of a chain, on the correspondence of its composite. -/
def chainBoxes (c : MorphismChain f m) (t : Fin m → I) : BoxMap.Config k (L.map f.toLoc).source :=
  relabel (castHom L (composePath_chainSeq c))
    (R.boxes (chainSeq c) fun j => t ⟨j, by have := j.2; have := length_chainSeq c; omega⟩)

/-- The boxes of a chain depend continuously on the parameters. -/
theorem continuous_chainBoxes (c : MorphismChain f m) : Continuous (chainBoxes R c) :=
  (continuous_relabel _).comp ((R.boxes (chainSeq c)).continuous.comp
    (continuous_pi fun _ => continuous_apply _))

/-- Where a parameter is `1` the boxes of a chain are those of the shorter chain. -/
theorem chainBoxes_one (c : MorphismChain f (m + 1)) (i : Fin (m + 1)) (t : Fin (m + 1) → I)
    (ht : t i = 1) : chainBoxes R c t = chainBoxes R (c.removeNth i) (t ∘ i.succAbove) := by
  obtain ⟨a, b, d, p, g, h, q, hwhole, hpl, hshort⟩ := exists_chainSeq_removeNth c i
  let T : ℕ → I := fun j => if h : j < m + 1 then t ⟨j, h⟩ else 1
  have hT : ∀ j (h : j < m + 1), T j = t ⟨j, h⟩ := fun j h => dif_pos h
  have hcomp := (congrArg composePath hwhole).symm.trans (composePath_chainSeq c)
  rw [chainBoxes, chainBoxes, relabel_boxes_congr R hwhole _ hcomp _ (fun j => T j)
      fun j j' hj => by
        have := j.2
        have := length_chainSeq c
        rw [hT j' (by omega)]
        exact congrArg t (Fin.ext hj),
    R.boxes_one p g h q T (by rw [hT _ (by omega)]; exact (congrArg t (Fin.ext hpl)).trans ht),
    relabel_castHom_castHom]
  refine relabel_boxes_congr R hshort.symm _ _ _ _ fun j j' hj => ?_
  have hj' : (j' : ℕ) < m := by
    have := j'.2
    have := length_chainSeq (c.removeNth i)
    omega
  show skip p.length T j = t (i.succAbove ⟨j', hj'⟩)
  by_cases hlt : (j' : ℕ) < i
  · rw [hj, hpl, skip, if_pos hlt, Fin.succAbove_of_castSucc_lt i ⟨j', hj'⟩ (Fin.lt_def.2 hlt)]
    exact dif_pos (by omega)
  · rw [hj, hpl, skip, if_neg hlt,
      Fin.succAbove_of_le_castSucc i ⟨j', hj'⟩ (Fin.le_def.2 (not_lt.1 hlt))]
    exact dif_pos (by omega)

/-- Where a parameter is `0` the boxes of a chain are the composites of those of its two halves. -/
theorem chainBoxes_zero (c : MorphismChain f m) (i : Fin m) (t : Fin m → I) (ht : t i = 0) :
    chainBoxes R c t = relabel (compHom L (c.above i) (c.below i) f (c.above_below i))
      (boxComp (chainBoxes R (c.after i) fun j => t ⟨i + 1 + j, by omega⟩)
        (chainBoxes R (c.before i) (t ∘ Fin.castLE i.isLt.le))) := by
  have hlb := length_chainSeq (c.before i)
  have hla := length_chainSeq (c.after i)
  obtain ⟨a, p, g, hp⟩ := exists_eq_cons (chainSeq (c.before i)) (by omega)
  obtain ⟨b, h, q, hq⟩ := exists_eq_toPath_comp (chainSeq (c.after i)) (by omega)
  have hpl : p.length = (i : ℕ) := by
    rw [hp, Quiver.Path.length_cons] at hlb
    omega
  let T : ℕ → I := fun j => if h : j < m then t ⟨j, h⟩ else 1
  have hT : ∀ j (h : j < m), T j = t ⟨j, h⟩ := fun j h => dif_pos h
  have hbefore : chainBoxes R (c.before i) (t ∘ Fin.castLE i.isLt.le) =
      relabel (castHom L ((congrArg composePath hp).symm.trans (composePath_chainSeq _)))
        (R.boxes (p.cons g) fun j => T j) :=
    relabel_boxes_congr R hp _ _ _ _ fun j j' hj => by
      have := j.2
      rw [hT j' (by omega)]
      exact congrArg t (Fin.ext hj)
  have hafter : chainBoxes R (c.after i) (fun j => t ⟨i + 1 + j, by omega⟩) =
      relabel (castHom L ((congrArg composePath hq).symm.trans (composePath_chainSeq _)))
        (R.boxes (h.toPath.comp q) fun j => T ((p.cons g).length + j)) :=
    relabel_boxes_congr R hq _ _ _ _ fun j j' hj => by
      have := j.2
      rw [Quiver.Path.length_cons, hpl, hT _ (by omega)]
      exact congrArg t (Fin.ext (show (i : ℕ) + 1 + j = i + 1 + j' by omega))
  have hwhole : chainSeq c = (p.cons g).comp (h.toPath.comp q) := by
    rw [chainSeq_eq_comp c i, hp, hq]
  rw [hbefore, hafter, relabel_compHom_castHom_right, relabel_compHom_castHom_left, chainBoxes,
    relabel_boxes_congr R hwhole _ ((congrArg composePath hwhole).symm.trans
      (composePath_chainSeq c)) _ (fun j => T j) fun j j' hj => by
      have := j.2
      have := length_chainSeq c
      rw [hT j' (by omega)]
      exact congrArg t (Fin.ext hj),
    R.boxes_zero p g h q T (by rw [hT _ (by omega)]; exact (congrArg t (Fin.ext hpl)).trans ht),
    relabel_castHom_compHom]

/-- **The refinement of the span data** that a spatial refinement of a lax functor gives. -/
def toDiagramRefinement (hC : HasNoIdentityComposites C) :
    (toDiagram L).SpatialRefinement hC k where
  boxes c := ⟨fun t => toBoxSpace (chainBoxes R c t),
    continuous_toBoxSpace.comp (continuous_chainBoxes R c)⟩
  boxes_one c i t ht a :=
    congrArg (fun e => LittleBoxes.boxOfConfig e a) (chainBoxes_one R c i t ht)
  boxes_zero {u w f m} c i t ht a b hab := by
    let e : BoxMap.Config k (L.map (c.above i).toLoc ≫ L.map (c.below i).toLoc).source :=
      boxComp (chainBoxes R (c.after i) fun j => t ⟨i + 1 + j, by omega⟩)
        (chainBoxes R (c.before i) (t ∘ Fin.castLE i.isLt.le))
    let p : (L.map (c.above i).toLoc ≫ L.map (c.below i).toLoc).carrier := ⟨(b, a), hab.symm⟩
    let η := compHom L (c.above i) (c.below i) f (c.above_below i)
    refine (congrArg (fun e' => LittleBoxes.boxOfConfig e' _) (chainBoxes_zero R c i t ht)).trans ?_
    refine Canon.LinkHomology.Box.ext ?_ ?_
    · show (relabel η e).lower (η.toEquiv p) = _
      rw [relabel_lower η e p]
      rfl
    · show (relabel η e).upper (η.toEquiv p) = _
      rw [relabel_upper η e p]
      rfl

end

section

variable {hC : HasNoIdentityComposites C} (r : (toDiagram L).SpatialRefinement hC k) {x y : C}
  {f : x ⟶ y} {m N : ℕ}

/-- The boxes of a chain, on the correspondence of any composite of its sequence. -/
def chainConfig (c : MorphismChain f m) {g : x ⟶ y} (h : f = g) (t : ℕ → I) :
    BoxMap.Config k (L.map g.toLoc).source :=
  relabel (castHom L h) (ofBoxSpace (r.boxes c fun j => t j))

/-- The boxes of a chain depend only on its sequence. -/
theorem chainConfig_congr {f' : x ⟶ y} {m' : ℕ} (c : MorphismChain f m) (c' : MorphismChain f' m')
    (h : chainSeq c = chainSeq c') {g : x ⟶ y} (hf : f = g) (hf' : f' = g) (t : ℕ → I) :
    chainConfig r c hf t = chainConfig r c' hf' t := by
  obtain rfl : m = m' := by
    have := congrArg Quiver.Path.length h
    rw [length_chainSeq, length_chainSeq] at this
    omega
  subst hf hf'
  obtain rfl := eq_of_heq (heq_of_chainSeq_eq rfl (heq_of_eq h)).2
  rfl

/-- The boxes of a chain, moved to another composite. -/
theorem relabel_chainConfig (c : MorphismChain f m) {g g' : x ⟶ y} (h : f = g) (h' : g = g')
    (t : ℕ → I) :
    relabel (castHom L h') (chainConfig r c h t) = chainConfig r c (h.trans h') t := by
  subst h h'
  rfl

/-- The family of boxes on the sequences of non-identity morphisms. -/
noncomputable def family (N : ℕ) : BoxFamily L k N := fun _ _ p hp t =>
  chainConfig r (exists_chainSeq_eq hC p hp.1 hp.2.1).choose_spec.choose_spec.choose
    ((composePath_chainSeq _).symm.trans (congrArg composePath
      (exists_chainSeq_eq hC p hp.1 hp.2.1).choose_spec.choose_spec.choose_spec)) t

/-- The boxes of the sequence of a chain are those of the chain. -/
theorem family_chainSeq (c : MorphismChain f m) (hp : IsChain N (chainSeq c)) (t : ℕ → I) :
    family r N (chainSeq c) hp t = chainConfig r c (composePath_chainSeq c).symm t :=
  chainConfig_congr r _ c (exists_chainSeq_eq hC _ hp.1 hp.2.1).choose_spec.choose_spec.choose_spec
    _ _ t

/-- Where a parameter is `1` the boxes of a chain are those of the shorter chain. -/
theorem chainConfig_one (c : MorphismChain f (m + 1)) (i : Fin (m + 1)) {g : x ⟶ y} (h : f = g)
    (t : ℕ → I) (ht : t i = 1) :
    chainConfig r c h t = chainConfig r (c.removeNth i) h (skip i t) := by
  have hs : (fun j : Fin (m + 1) => t j) ∘ i.succAbove = fun j : Fin m => skip i t j := by
    funext j
    rw [Function.comp_apply, skip]
    split_ifs with h
    · rw [Fin.succAbove_of_castSucc_lt i j (Fin.lt_def.2 h), Fin.val_castSucc]
    · rw [Fin.succAbove_of_le_castSucc i j (Fin.le_def.2 (not_lt.1 h)), Fin.val_succ]
  have hb : r.boxes c (fun j => t j) = r.boxes (c.removeNth i) fun j => skip i t j := by
    rw [← hs]
    exact Canon.LinkHomology.BoxSpace.ext (funext fun a => r.boxes_one c i (fun j => t j) ht a)
  exact congrArg (fun e => relabel (castHom L h) (ofBoxSpace e)) hb

/-- Where a parameter is `0` the boxes of a chain are the composites of those of its two halves. -/
theorem chainConfig_zero (c : MorphismChain f m) (i : Fin m) {g₁ : x ⟶ c.obj i} {g₂ : c.obj i ⟶ y}
    {g : x ⟶ y} (h₁ : c.above i = g₁) (h₂ : c.below i = g₂) (h : f = g) (h' : g₁ ≫ g₂ = g)
    (t : ℕ → I) (ht : t i = 0) :
    chainConfig r c h t = relabel (compHom L g₁ g₂ g h')
      (boxComp (chainConfig r (c.after i) h₂ (Burnside.shift (i + 1) t))
        (chainConfig r (c.before i) h₁ t)) := by
  subst h₁ h₂ h
  have key : ∀ p : (L.map (c.above i).toLoc ≫ L.map (c.below i).toLoc).carrier,
      (r.boxes c fun j => t j).box
          ((compHom L (c.above i) (c.below i) f (c.above_below i)).toEquiv p) =
        ((r.boxes (c.before i) fun j => t j).box p.1.2).comp
          ((r.boxes (c.after i) fun j => Burnside.shift (i + 1) t j).box p.1.1) := fun p =>
    r.boxes_zero c i (fun j => t j) ht p.1.2 p.1.1 p.2.symm
  refine config_ext_of_hom (compHom L (c.above i) (c.below i) f (c.above_below i)) (fun p => ?_)
    fun p => ?_
  · rw [relabel_lower]
    exact congrArg Canon.LinkHomology.Box.lower (key p)
  · rw [relabel_upper]
    exact congrArg Canon.LinkHomology.Box.upper (key p)

/-- The boxes of a chain depend continuously on the parameters. -/
theorem continuous_chainConfig (c : MorphismChain f m) {g : x ⟶ y} (h : f = g) :
    Continuous (chainConfig r c h) :=
  (continuous_relabel _).comp (continuous_ofBoxSpace.comp
    ((r.boxes c).continuous.comp (continuous_pi fun _ => continuous_apply _)))

/-- The family of boxes of a refinement of the span data is coherent. -/
theorem coherent_family : Coherent L k (family r N) where
  continuous x y p hp := by
    obtain ⟨m, f, c, rfl⟩ := exists_chainSeq_eq hC p hp.1 hp.2.1
    rw [show family r N (chainSeq c) hp = chainConfig r c _ from
      funext fun t => family_chainSeq r c hp t]
    exact continuous_chainConfig r c _
  dep x y p hp t t' h := by
    obtain ⟨m, f, c, rfl⟩ := exists_chainSeq_eq hC p hp.1 hp.2.1
    rw [length_chainSeq] at h
    have ht : (fun j : Fin m => t j) = fun j : Fin m => t' j :=
      funext fun j => h j (Nat.succ_lt_succ j.2)
    rw [family_chainSeq, family_chainSeq, chainConfig, chainConfig, ht]
  zero x z P hP t e h := by
    obtain ⟨m, f, c, rfl⟩ := exists_chainSeq_eq hC P hP.1 hP.2.1
    obtain ⟨y, p, q, hp, hq, hpq, ht, rfl⟩ := h
    have hl := congrArg Quiver.Path.length hpq
    rw [length_chainSeq, Quiver.Path.length_comp] at hl
    have hp0 := hp.2.1
    have hq0 := hq.2.1
    obtain ⟨i, hi⟩ : ∃ i : Fin m, (i : ℕ) + 1 = p.length := ⟨⟨p.length - 1, by omega⟩, by
      show p.length - 1 + 1 = p.length
      omega⟩
    obtain ⟨rfl, h₁, h₂⟩ := Quiver.Path.eq_of_comp_eq_comp_of_length_eq _ _ p q
      ((chainSeq_eq_comp c i).symm.trans hpq) ((length_chainSeq _).trans hi)
    obtain rfl := eq_of_heq h₁
    obtain rfl := eq_of_heq h₂
    rw [family_chainSeq, family_chainSeq, family_chainSeq, length_chainSeq]
    refine chainConfig_zero r c i _ _ _ _ t ?_
    rw [← ht, length_chainSeq, Nat.add_sub_cancel]
  one x z P hP t e h := by
    obtain ⟨m, f, c, rfl⟩ := exists_chainSeq_eq hC P hP.1 hP.2.1
    obtain ⟨a, b, d, p, g, g', q, hP', hpq, ht, rfl⟩ := h
    have hl := congrArg Quiver.Path.length hpq
    simp only [length_chainSeq, Quiver.Path.length_comp, Quiver.Path.length_cons,
      Quiver.Path.length_toPath] at hl
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin (m + 1), (i : ℕ) = p.length := ⟨⟨p.length, by omega⟩, rfl⟩
    have hshort := (chainSeq_removeNth hpq hi.symm).symm
    rw [family_chainSeq, ← hi, BoxFamily.congr (family r N) hshort hP' (hshort ▸ hP'),
      family_chainSeq, relabel_castHom_castHom, relabel_chainConfig]
    exact chainConfig_one r c i _ t (hi ▸ ht)

/-- Two refinements of span data with the same boxes are equal. -/
theorem refinement_ext {F : Canon.LinkHomology.BurnsideFunctor C} {r r' : F.SpatialRefinement hC k}
    (h : ∀ {x y : C} {f : x ⟶ y} {m : ℕ} (c : MorphismChain f m) (t : Fin m → I),
      r.boxes c t = r'.boxes c t) : r = r' := by
  obtain ⟨b, _, _⟩ := r
  obtain ⟨b', _, _⟩ := r'
  have hb : @b = @b' := by
    funext x y f m c
    exact ContinuousMap.ext fun t => h c t
  subst hb
  rfl

/-- Every spatial refinement of the span data of a lax functor is that of an official spatial
refinement of the functor. -/
theorem exists_toDiagramRefinement_eq (hN : ChainLengthLE C N) :
    ∃ R : SpatialRefinement L k, toDiagramRefinement R hC = r := by
  obtain ⟨D, B, hmap, hB, hnil, h0, h1, hfirst, hmiddle, hlast⟩ :=
    exists_diagram_boxes_of_coherent_all hN (coherent_family r)
  refine ⟨⟨D, B, fun p t a => hmap p t a, fun x t => hnil x t, fun p f g q t ht => h0 p f g q t ht,
    fun p f g q t ht => h1 p f g q t ht, fun q t => hfirst q t,
    fun p q t hp hq => hmiddle p q t hp hq, fun p t => hlast p t⟩,
    refinement_ext fun {x y f m} c t => ?_⟩
  let T : ℕ → I := fun j => if h : j < m then t ⟨j, h⟩ else 1
  have hT : ∀ j : Fin m, T j = t j := fun j => dif_pos j.2
  have hc : IsChain N (chainSeq c) :=
    ⟨noIdentity_chainSeq c, by rw [length_chainSeq]; omega, hN _ (noIdentity_chainSeq c)⟩
  have h := (hB (chainSeq c) hc T).trans (family_chainSeq r c hc T)
  have hb : (B (chainSeq c) fun j => t ⟨j, by have := j.2; have := length_chainSeq c; omega⟩) =
      chainConfig r c (composePath_chainSeq c).symm T :=
    (congrArg (B (chainSeq c)) (funext fun j => (hT ⟨j, _⟩).symm)).trans h
  have hr : r.boxes c (fun j => T j) = r.boxes c t := congrArg (r.boxes c) (funext hT)
  show toBoxSpace (relabel (castHom L (composePath_chainSeq c)) (B (chainSeq c) _)) = _
  rw [hb, relabel_chainConfig, chainConfig, hr]
  rfl

end

/-- Official spatial refinements with the same refinement of the span data are equal. -/
theorem injective_toDiagramRefinement (hC : HasNoIdentityComposites C) : Function.Injective
    fun R : SpatialRefinement L k => toDiagramRefinement R hC := fun R R' h => by
  refine Refinements.eq_of_boxes_eq fun x y p hp h0 t => ?_
  obtain ⟨m, f, c, rfl⟩ := exists_chainSeq_eq hC p hp h0
  have h' : chainBoxes R c (fun j : Fin m => t j) = chainBoxes R' c fun j : Fin m => t j :=
    congrArg (fun r : (toDiagram L).SpatialRefinement hC k =>
      ofBoxSpace (r.boxes c fun j : Fin m => t j)) h
  have h'' := congrArg (relabel (castHom L (composePath_chainSeq c).symm)) h'
  rw [chainBoxes, chainBoxes, relabel_castHom_castHom, relabel_castHom_castHom] at h''
  exact h''

/-- **Spatial refinements of diagrams.** On a category whose chains of non-identity morphisms have
bounded length, the official spatial refinements of a lax functor to the Burnside category
correspond one to one to the spatial refinements of its span data. -/
theorem bijective_toDiagramRefinement {N : ℕ} (hN : ChainLengthLE C N)
    (hC : HasNoIdentityComposites C) : Function.Bijective
      fun R : SpatialRefinement L k => toDiagramRefinement R hC :=
  ⟨injective_toDiagramRefinement hC, fun r => exists_toDiagramRefinement_eq r hN⟩

end Published3.Links.DiagramRefinements
