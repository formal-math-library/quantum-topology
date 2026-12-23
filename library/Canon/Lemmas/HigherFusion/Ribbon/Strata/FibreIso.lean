import Canon.Lemmas.HigherFusion.Ribbon.Strata.ConjugateChain

/-!
# Isomorphisms of the fibres of a bundle over the simplex

Bundles over the simplex and their isomorphisms are carried along isomorphisms of the fibres over
the vertices.

## Main definitions

* `HigherFusion.Region.SimplexBundle.fibreConjugation`: for a bundle.
* `HigherFusion.Region.BundleChain.fibreConj`: for a chain of isomorphisms of bundles.
-/

open CategoryTheory Set

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube IsSmooth isSmooth_fst)

variable {P Q : ParameterSpace} {q n : ℕ}

/-- Families of regions with their framed maps form a category. -/
instance : Category (Region P) where
  Hom := Map
  id := Map.id
  comp := Map.comp
  id_comp := Map.id_comp
  comp_id := Map.comp_id
  assoc := Map.comp_assoc

/-- Isomorphisms pull back along smooth maps of the parameters. -/
@[simps]
def pullIso {D D' : Region Q} (e : D ≅ D') (g : P.Point → Q.Point) (hg : IsSmooth g) :
    D.pull g ≅ D'.pull g where
  hom := Map.pull e.hom g hg
  inv := Map.pull e.inv g hg
  hom_inv_id := congrArg (fun f => Map.pull f g hg) e.hom_inv_id
  inv_hom_id := congrArg (fun f => Map.pull f g hg) e.inv_hom_id

section Iso

variable {D D' : Region P} (e : D ≅ D')

/-- Isomorphisms are defined everywhere. -/
theorem U_iso : Map.U e.hom = D.space :=
  (Map.subset e.hom).antisymm fun _ hx => ((congrArg Map.U e.hom_inv_id).ge hx).1

/-- Isomorphisms lead to the other region. -/
theorem mem_iso {x : P.Space} (hx : x ∈ D.space) : (Map.ψ e.hom x, x.2) ∈ D'.space :=
  (Map.isFramedMap e.hom).mapsTo x ((U_iso e).ge hx)

/-- The inverse of an isomorphism is inverse to it. -/
theorem inv_hom_iso {x : P.Space} (hx : x ∈ D.space) :
    Map.ψ e.inv (Map.ψ e.hom x, x.2) = x.1 ∧
      ∀ t, Map.frame e.inv (Map.ψ e.hom x, x.2) t * Map.frame e.hom x t = 1 := by
  have hx' : x ∈ Map.compSet e.hom e.inv := (congrArg Map.U e.hom_inv_id).ge hx
  refine ⟨(Map.comp_ψ e.hom e.inv hx').symm.trans ?_, fun t =>
    (Map.comp_frame e.hom e.inv hx' t).symm.trans ?_⟩
  · exact (congrArg (fun f => Map.ψ f x) e.hom_inv_id).trans (Map.id_ψ hx)
  · exact (congrArg (fun f => Map.frame f x t) e.hom_inv_id).trans (Map.id_frame hx t)

end Iso

/-- The part in a set of the product of a region with a cube. -/
theorem resolved_eq {D : Region P} {j : ℕ} {S : Set (P.prod (cube j)).Space}
    (hS : ∀ x ∈ S, (x.1, x.2.1) ∈ D.space) :
    resolved D S = ⟨S, (D.pull Prod.fst).wall, (D.pull Prod.fst).box⟩ :=
  Region.ext (inter_eq_right.2 hS) rfl rfl

/-- An isomorphism of regions is one of corresponding parts of their products with a cube. -/
theorem isFramedMap_iso {D D' : Region P} (e : D ≅ D') {j : ℕ}
    {S T : Set (P.prod (cube j)).Space} (hS : ∀ x ∈ S, (x.1, x.2.1) ∈ D.space)
    (hT : ∀ x ∈ T, (x.1, x.2.1) ∈ D'.space)
    (h : ∀ x : (P.prod (cube j)).Space, (x.1, x.2.1) ∈ D.space →
      ((Map.ψ e.hom (x.1, x.2.1), x.2) ∈ T ↔ x ∈ S)) :
    IsFramedMap (resolved D S) (resolved D' T) S (S.indicator fun x => Map.ψ e.hom (x.1, x.2.1))
      (S.indicator fun x => Map.frame e.hom (x.1, x.2.1)) := by
  let e' := pullIso (P := P.prod (cube j)) e Prod.fst isSmooth_fst
  have h' := Map.isFramedMap e'.hom
  rw [U_iso e'] at h'
  rw [resolved_eq hS, resolved_eq hT]
  exact h'.restrict hS hT h

namespace SimplexBundle

variable (b : SimplexBundle P n) {D D' : Fin (n + 1) → Region P} (e : ∀ j, D j ≅ D' j)

/-- The resolutions carried along isomorphisms of the fibres. -/
def fibreSet (j : Fin (n + 1)) : Set (P.prod (cube j)).Space :=
  {x | (x.1, x.2.1) ∈ (D' j).space ∧ (Map.ψ (e j).inv (x.1, x.2.1), x.2) ∈ b.U j}

/-- The isomorphisms of the fibres carry the resolutions to each other. -/
theorem mem_fibreSet_iff (j : Fin (n + 1)) {x : (P.prod (cube j)).Space}
    (hx : (x.1, x.2.1) ∈ (D j).space) :
    (Map.ψ (e j).hom (x.1, x.2.1), x.2) ∈ b.fibreSet e j ↔ x ∈ b.U j :=
  (and_iff_right (mem_iso (e j) hx)).trans
    (iff_of_eq (congrArg (fun y => (y, x.2) ∈ b.U j) (inv_hom_iso (e j) hx).1))

/-- The resolutions lie in the products of the fibres with the closed cubes. -/
theorem subset_of_fibre_eq (h : b.fibre = D) (j : Fin (n + 1)) {x : (P.prod (cube j)).Space}
    (hx : x ∈ b.U j) : (x.1, x.2.1) ∈ (D j).space ∧ ∀ k, x.2.2 k ∈ Icc 0 1 :=
  h ▸ b.subset j x hx

/-- The conjugation of a bundle by isomorphisms of the fibres. -/
def fibreConjugation (h : b.fibre = D) : b.Conjugation where
  fibre := D'
  U := b.fibreSet e
  map j := (b.U j).indicator fun x => Map.ψ (e j).hom (x.1, x.2.1)
  mapFrame j := (b.U j).indicator fun x => Map.frame (e j).hom (x.1, x.2.1)
  inv j := (b.fibreSet e j).indicator fun x => Map.ψ (e j).inv (x.1, x.2.1)
  invFrame j := (b.fibreSet e j).indicator fun x => Map.frame (e j).inv (x.1, x.2.1)
  exists_isOpen j := by
    obtain ⟨O, hO, h'⟩ := b.exists_isOpen j
    let e' := pullIso (P := P.prod (cube j)) (e j).symm Prod.fst isSmooth_fst
    have he : ContinuousOn (fun x => (Map.ψ e'.hom x, x.2)) (Map.U e'.hom) :=
      (Map.continuousOn_ψ e'.hom).prodMk continuous_snd.continuousOn
    rw [U_iso] at he
    obtain ⟨W, hW, hc⟩ := continuousOn_iff'.1 he O hO
    refine ⟨W, hW, Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · have := h'.le hx.2
      exact ⟨(hc.le ⟨this.1, hx.1⟩).1, hx.1, this.2.2⟩
    · exact ⟨hx.2.1, h'.ge ⟨(hc.ge ⟨hx.1, hx.2.1⟩).1, h ▸ mem_iso (e j).symm hx.2.1, hx.2.2⟩⟩
  generic j x hx hu := ⟨hx, b.generic j _ (h ▸ mem_iso (e j).symm hx) hu⟩
  isFramedMap_map j := by
    subst h
    exact isFramedMap_iso (e j) (fun x hx => (b.subset j x hx).1) (fun _ hx => hx.1)
      fun _ => b.mem_fibreSet_iff e j
  isFramedMap_inv j := by
    subst h
    exact isFramedMap_iso (e j).symm (fun _ hx => hx.1) (fun x hx => (b.subset j x hx).1)
      fun x hx => (and_iff_right hx).symm
  inv_map j x hx := by
    have hD := (b.subset_of_fibre_eq h j hx).1
    have he := inv_hom_iso (e j) hD
    have hx' := (b.mem_fibreSet_iff e j hD).2 hx
    rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx', indicator_of_mem hx']
    exact he
  map_inv j x hx := by
    have he := inv_hom_iso (e j).symm hx.1
    rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx.2, indicator_of_mem hx.2]
    exact he

/-- The link maps of a bundle carried along isomorphisms of the fibres. -/
theorem fibreConjugation_link (h : b.fibre = D) {i j : Fin (n + 1)} (hij : i ≤ j)
    {x : (P.prod (cube j)).Space} (hx : x ∈ b.fibreSet e j) (hi : x.2.2 ∈ face i j) :
    (b.fibreConjugation e h).bundle.link i j hij x = Map.ψ (e i).hom
        (b.link i j hij (Map.ψ (e j).inv (x.1, x.2.1), x.2), x.2.1) ∧
      ∀ t, (b.fibreConjugation e h).bundle.frame i j hij x t = Map.frame (e i).hom
        (b.link i j hij (Map.ψ (e j).inv (x.1, x.2.1), x.2), x.2.1) t *
          (b.frame i j hij (Map.ψ (e j).inv (x.1, x.2.1), x.2) t *
            Map.frame (e j).inv (x.1, x.2.1) t) := by
  have e₁ : (b.fibreConjugation e h).inv j x = Map.ψ (e j).inv (x.1, x.2.1) :=
    indicator_of_mem hx fun x => Map.ψ (e j).inv (x.1, x.2.1)
  have e₂ : (b.fibreConjugation e h).invFrame j x = Map.frame (e j).inv (x.1, x.2.1) :=
    indicator_of_mem hx fun x => Map.frame (e j).inv (x.1, x.2.1)
  have hw := b.toLower_mem hij hx.2 hi
  have h₁ := (b.fibreConjugation e h).link_eq hij hx hi
  have h₂ := (b.fibreConjugation e h).frame_eq hij hx hi
  rw [e₁] at h₁
  rw [e₁, e₂] at h₂
  exact ⟨h₁.trans (indicator_of_mem hw fun x => Map.ψ (e i).hom (x.1, x.2.1)), fun t =>
    (h₂ t).trans (congrArg (· * _) (congrFun (indicator_of_mem hw fun x =>
      Map.frame (e i).hom (x.1, x.2.1)) t))⟩

/-- Carrying a bundle along isomorphisms of the fibres and back changes nothing. -/
theorem fibreConjugation_symm (h : b.fibre = D) : ((b.fibreConjugation e h).bundle.fibreConjugation
    (D := D') (fun j => (e j).symm) rfl).bundle = b := by
  have hS (j : Fin (n + 1)) :
      (b.fibreConjugation e h).bundle.fibreSet (fun j => (e j).symm) j = b.U j :=
    Set.ext fun x => ⟨fun hx => (b.mem_fibreSet_iff e j hx.1).1 hx.2, fun hx =>
      ⟨(b.subset_of_fibre_eq h j hx).1,
        (b.mem_fibreSet_iff e j (b.subset_of_fibre_eq h j hx).1).2 hx⟩⟩
  refine ext_of_mem h.symm (funext hS) fun i j hij x hx hi => ?_
  have hx' : x ∈ b.U j := (hS j).le hx
  have h₁ := (b.fibreConjugation e h).bundle.fibreConjugation_link (fun j => (e j).symm) rfl hij
    hx hi
  have h₂ := b.fibreConjugation_link e h hij hx.2 hi
  have h₃ := inv_hom_iso (e j) hx.1
  have hw := (b.subset_of_fibre_eq h i (b.toLower_mem hij hx' hi)).1
  have h₄ := inv_hom_iso (e i) hw
  dsimp only [Iso.symm_inv, Iso.symm_hom] at h₁ h₂ h₃ h₄
  rw [h₃.1] at h₂
  rw [h₂.1] at h₁
  refine ⟨h₁.1.trans h₄.1, funext fun t => (h₁.2 t).trans ?_⟩
  rw [h₂.2]
  have key (A B C E F : Matrix (Fin 3) (Fin 3) ℝ) (h : A * B = 1) (h' : E * F = 1) :
      A * (B * (C * E) * F) = C := by
    rw [mul_assoc B, mul_assoc C, h', mul_one, ← mul_assoc, h, one_mul]
  exact key _ _ _ _ _ (h₄.2 t) (h₃.2 t)

end SimplexBundle

namespace BundleChain

variable (c : BundleChain P q n) {D D' : Fin (q + 1) → Fin (n + 1) → Region P}
  (e : ∀ a j, D a j ≅ D' a j) (h : ∀ a, (c.bundle a).fibre = D a)

/-- A chain carried along isomorphisms of the fibres. -/
def fibreConj : BundleChain P q n :=
  c.conj fun a => (c.bundle a).fibreConjugation (e a) (h a)

/-- The isomorphisms of a chain carried along isomorphisms of the fibres. -/
theorem fibreConj_iso {a : Fin (q + 1)} (b : Fin (q + 1)) {j : Fin (n + 1)}
    {x : (P.prod (cube j)).Space} (hx : x ∈ (c.bundle a).fibreSet (e a) j) :
    (c.fibreConj e h).iso a b j x = Map.ψ (e b j).hom
        (c.iso a b j (Map.ψ (e a j).inv (x.1, x.2.1), x.2), x.2.1) ∧
      ∀ t, (c.fibreConj e h).isoFrame a b j x t = Map.frame (e b j).hom
        (c.iso a b j (Map.ψ (e a j).inv (x.1, x.2.1), x.2), x.2.1) t *
          (c.isoFrame a b j (Map.ψ (e a j).inv (x.1, x.2.1), x.2) t *
            Map.frame (e a j).inv (x.1, x.2.1) t) := by
  let κ (a : Fin (q + 1)) := (c.bundle a).fibreConjugation (e a) (h a)
  have e₁ : (κ a).inv j x = Map.ψ (e a j).inv (x.1, x.2.1) :=
    indicator_of_mem hx fun x => Map.ψ (e a j).inv (x.1, x.2.1)
  have e₂ : (κ a).invFrame j x = Map.frame (e a j).inv (x.1, x.2.1) :=
    indicator_of_mem hx fun x => Map.frame (e a j).inv (x.1, x.2.1)
  have hw := c.iso_mem a b hx.2
  have h' := c.conjIso_of_mem (κ := κ) b hx
  rw [e₁, e₂] at h'
  exact ⟨h'.1.trans (indicator_of_mem hw fun x => Map.ψ (e b j).hom (x.1, x.2.1)), fun t =>
    (h'.2 t).trans (congrArg (· * _) (congrFun (indicator_of_mem hw fun x =>
      Map.frame (e b j).hom (x.1, x.2.1)) t))⟩

/-- Carrying a chain along isomorphisms of the fibres and back changes nothing. -/
theorem fibreConj_symm :
    (c.fibreConj e h).fibreConj (D := D') (fun a j => (e a j).symm) (fun _ => rfl) = c := by
  refine ext_of_mem (funext fun a => (c.bundle a).fibreConjugation_symm (e a) (h a))
    fun a b j x hx => ?_
  have hx' : x ∈ (c.bundle a).U j :=
    (congrArg (fun b : SimplexBundle P n => x ∈ b.U j)
      ((c.bundle a).fibreConjugation_symm (e a) (h a))).mp hx
  have h₁ := (c.fibreConj e h).fibreConj_iso (D := D') (fun a j => (e a j).symm) (fun _ => rfl) b hx
  have h₂ := c.fibreConj_iso e h b hx.2
  have h₃ := inv_hom_iso (e a j) hx.1
  have h₄ := inv_hom_iso (e b j)
    ((c.bundle b).subset_of_fibre_eq (h b) j (c.iso_mem a b hx')).1
  dsimp only [Iso.symm_inv, Iso.symm_hom] at h₁ h₂ h₃ h₄
  rw [h₃.1] at h₂
  rw [h₂.1] at h₁
  refine ⟨h₁.1.trans h₄.1, funext fun t => (h₁.2 t).trans ?_⟩
  rw [h₂.2]
  have key (A B C E F : Matrix (Fin 3) (Fin 3) ℝ) (h : A * B = 1) (h' : E * F = 1) :
      A * (B * (C * E) * F) = C := by
    rw [mul_assoc B, mul_assoc C, h', mul_one, ← mul_assoc, h, one_mul]
  exact key _ _ _ _ _ (h₄.2 t) (h₃.2 t)

end BundleChain

end HigherFusion.Region

end
