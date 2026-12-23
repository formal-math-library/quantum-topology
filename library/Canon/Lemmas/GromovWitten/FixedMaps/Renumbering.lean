/-
Renumberings of the graphs of fixed maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.GluingMap
import Canon.Lemmas.GromovWitten.FixedMaps.NumberedParts
import Canon.Lemmas.GromovWitten.FixedMaps.Relabelling

/-!
# Renumberings

The vertices and covers of the graph of a fixed map can be numbered anew.  This permutes the moduli
spaces of the curves at the vertices and the numbers of their marked points, and two families of
curves are glued to isomorphic maps exactly when a renumbering carries one to the other.

## Main definitions

* `GromovWitten.FixedMaps.IsRenumbering`: two numbered graphs differ by a renumbering.
* `GromovWitten.FixedMaps.IsRenumbering.homeomorph`: what it does to the moduli spaces.

## Main results

* `GromovWitten.FixedMaps.exists_isRenumbering`
* `GromovWitten.FixedMaps.glueMap_eq_iff`
* `GromovWitten.FixedMaps.eq_of_glueMap_eq`
-/

open Function Set Topology GromovWitten.TorusKnotBrane StableMappingClass.Moduli
open scoped OnePoint Manifold

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli)

variable {g d h n a b e : ℕ}

/-- The **renumberings**: permutations of the vertices over `0`, of those over `∞`, and of the
covers. -/
abbrev Renumbering (a b e : ℕ) : Type :=
  Equiv.Perm (Fin a) × Equiv.Perm (Fin b) × Equiv.Perm (Fin e)

namespace Renumbering

variable (ρ : Renumbering a b e)

/-- The new number of a vertex. -/
def vertex : Equiv.Perm (Fin a ⊕ Fin b) :=
  Equiv.sumCongr ρ.1 ρ.2.1

/-- The new number of an end of a cover or a marked point. -/
def slot : Equiv.Perm (Fin e × Bool ⊕ Fin n) :=
  Equiv.sumCongr (ρ.2.2.prodCongr (Equiv.refl _)) (Equiv.refl _)

@[simp]
theorem isRight_vertex (v : Fin a ⊕ Fin b) : (ρ.vertex v).isRight = v.isRight := by
  cases v <;> rfl

end Renumbering

/-- The numbered graph `Γ'` with the marked points `m'` is `Γ` with the marked points `m`, numbered
anew by `ρ`. -/
structure IsRenumbering (ρ : Renumbering a b e) (Γ : FixedGraph g d h a b e)
    (m : Fin n → Fin a ⊕ Fin b) (Γ' : FixedGraph g d h a b e) (m' : Fin n → Fin a ⊕ Fin b) :
    Prop where
  genus : ∀ v, Γ'.genus (ρ.vertex v) = Γ.genus v
  degree : ∀ k, Γ'.degree (ρ.2.2 k) = Γ.degree k
  slotVertex : ∀ x, slotVertex Γ' m' (ρ.slot x) = ρ.vertex (slotVertex Γ m x)

namespace IsRenumbering

variable {ρ : Renumbering a b e} {Γ Γ' : FixedGraph g d h a b e} {m m' : Fin n → Fin a ⊕ Fin b}
  (hρ : IsRenumbering ρ Γ m Γ' m')

include hρ

theorem symm : IsRenumbering ρ⁻¹ Γ' m' Γ m where
  genus v := by
    obtain ⟨v, rfl⟩ := ρ.vertex.surjective v
    rw [hρ.genus]
    exact congrArg Γ.genus (ρ.vertex.symm_apply_apply v)
  degree k := by
    obtain ⟨k, rfl⟩ := ρ.2.2.surjective k
    rw [hρ.degree]
    exact congrArg Γ.degree (ρ.2.2.symm_apply_apply k)
  slotVertex x := by
    obtain ⟨x, rfl⟩ := ρ.slot.surjective x
    rw [hρ.slotVertex]
    exact (congrArg _ (ρ.slot.symm_apply_apply x)).trans
      (ρ.vertex.symm_apply_apply (FixedMaps.slotVertex Γ m x)).symm

/-- The special points at a vertex are permuted. -/
theorem perm_slots (v : Fin a ⊕ Fin b) :
    ((slots Γ m v).map ρ.slot).Perm (slots Γ' m' (ρ.vertex v)) := by
  refine (List.perm_ext_iff_of_nodup (nodup_slots.map ρ.slot.injective) nodup_slots).2 fun x => ?_
  obtain ⟨x, rfl⟩ := ρ.slot.surjective x
  rw [List.mem_map_of_injective ρ.slot.injective, mem_slots, mem_slots, hρ.slotVertex,
    ρ.vertex.apply_eq_iff_eq]

theorem length_slots (v : Fin a ⊕ Fin b) :
    (slots Γ' m' (ρ.vertex v)).length = (slots Γ m v).length := by
  rw [← (hρ.perm_slots v).length_eq, List.length_map]

theorem isPoint_iff {v : Fin a ⊕ Fin b} : IsPoint Γ' m' (ρ.vertex v) ↔ IsPoint Γ m v := by
  rw [IsPoint, IsPoint, hρ.length_slots, hρ.genus]

theorem numPoints_eq (v : Fin a ⊕ Fin b) :
    numPoints Γ' m' (ρ.vertex v) = numPoints Γ m v := by
  rw [numPoints, numPoints, hρ.length_slots]
  exact if_congr hρ.isPoint_iff rfl rfl

/-- The new numbers of the marked points of the curve at a vertex. -/
theorem exists_label (v : Fin a ⊕ Fin b) :
    ∃ σ : Fin (numPoints Γ m v) ≃ Fin (numPoints Γ' m' (ρ.vertex v)), ¬ IsPoint Γ m v →
      ∀ x s, (slots Γ' m' (ρ.vertex v))[(σ x : ℕ)]? = some (ρ.slot s) ↔
        (slots Γ m v)[(x : ℕ)]? = some s := by
  by_cases hv : IsPoint Γ m v
  · exact ⟨finCongr (hρ.numPoints_eq v).symm, fun h => absurd hv h⟩
  have hN : numPoints Γ m v = (slots Γ m v).length := if_neg hv
  have hN' : numPoints Γ' m' (ρ.vertex v) = (slots Γ' m' (ρ.vertex v)).length :=
    if_neg (mt hρ.isPoint_iff.1 hv)
  have hex (x : Fin (numPoints Γ m v)) : ∃ y : Fin (numPoints Γ' m' (ρ.vertex v)), ∃ s,
      (slots Γ m v)[(x : ℕ)]? = some s ∧
        (slots Γ' m' (ρ.vertex v))[(y : ℕ)]? = some (ρ.slot s) := by
    have hx := List.getElem?_eq_getElem (hN ▸ x.2 : (x : ℕ) < (slots Γ m v).length)
    obtain ⟨y, hy⟩ := List.mem_iff_getElem?.1 ((hρ.perm_slots v).mem_iff.1
      (List.mem_map_of_mem (List.mem_of_getElem? hx)))
    exact ⟨⟨y, hN' ▸ (List.getElem?_eq_some_iff.1 hy).1⟩, _, hx, hy⟩
  choose σ s hs hs' using hex
  have hσ : Injective σ := fun x y hxy => by
    have h : some (ρ.slot (s x)) = some (ρ.slot (s y)) := by rw [← hs', ← hs', hxy]
    have h := (hs x).trans ((congrArg some (ρ.slot.injective (Option.some_injective _ h))).trans
      (hs y).symm)
    exact Fin.ext ((List.getElem?_inj (hN ▸ x.2) nodup_slots).1 h)
  refine ⟨.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).2 ⟨hσ, by
    rw [Fintype.card_fin, Fintype.card_fin, hρ.numPoints_eq]⟩), fun _ x t => ?_⟩
  rw [Equiv.ofBijective_apply, hs', hs]
  exact ⟨fun h => congrArg some (ρ.slot.injective (Option.some_injective _ h)),
    fun h => congrArg some (congrArg _ (Option.some_injective _ h))⟩

/-- The new number of a marked point of the curve at a vertex. -/
def label (v : Fin a ⊕ Fin b) : Fin (numPoints Γ m v) ≃ Fin (numPoints Γ' m' (ρ.vertex v)) :=
  (hρ.exists_label v).choose

theorem getElem?_slots_label {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v)
    (x : Fin (numPoints Γ m v)) (s : Fin e × Bool ⊕ Fin (h + n)) :
    (slots Γ' m' (ρ.vertex v))[(hρ.label v x : ℕ)]? = some (ρ.slot s) ↔
      (slots Γ m v)[(x : ℕ)]? = some s :=
  (hρ.exists_label v).choose_spec hv x s

/-- What a renumbering does to the curves at the vertices: the moduli spaces are permuted, and the
marked points get new numbers. -/
def homeomorph : (∀ v, Moduli (Γ.genus v) (numPoints Γ m v)) ≃ₜ
    ∀ v, Moduli (Γ'.genus v) (numPoints Γ' m' v) :=
  Homeomorph.piCongr ρ.vertex fun v =>
    relabelModuli (congrArg Fin.val (hρ.genus v).symm) (hρ.label v)

theorem homeomorph_apply (x : ∀ v, Moduli (Γ.genus v) (numPoints Γ m v)) (v : Fin a ⊕ Fin b) :
    hρ.homeomorph x (ρ.vertex v) =
      relabelModuli (congrArg Fin.val (hρ.genus v).symm) (hρ.label v) (x v) :=
  Equiv.piCongr_apply_apply _ _ _ _

/-- **A map that is put together along a graph** is put together along the graph with new numbers,
too. -/
theorem isAssembly {C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v)}
    {C' : ∀ v, StableNodalCurve (Γ'.genus v) (numPoints Γ' m' v)} {f : StableMap g (h + n) d}
    {i : ∀ v, (C' v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier}
    (hA : IsAssembly Γ' m' C' f i j)
    (φ : ∀ v, RiemannSurface.Biholomorph (C v).carrier (C' (ρ.vertex v)).carrier)
    (hφ : ∀ v, Sym2.map (φ v).toEquiv '' (C v).nodePairs = (C' (ρ.vertex v)).nodePairs ∧
      ∀ x, (C' (ρ.vertex v)).mark (hρ.label v x) = (φ v).toEquiv ((C v).mark x)) :
    IsAssembly Γ m C f (fun v => i (ρ.vertex v) ∘ (φ v).toEquiv) fun k => j (ρ.2.2 k) := by
  refine ⟨fun v hv => (if_neg hv).symm, fun v hv => ?_, fun k => ?_, ?_, fun z => ?_,
    fun v x y hv hx => ?_, fun y s hy hs => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hA.curve _ (mt hρ.isPoint_iff.1 hv)
    exact ⟨h₁.comp (φ v).mdifferentiable_toFun, h₂.comp (biholHomeomorph (φ v)).isOpenEmbedding,
      fun x => (h₃ _).trans (congrArg _ (ρ.isRight_vertex v))⟩
  · rw [← hρ.degree]
    exact hA.cover _
  · refine (congrArg Bijective (funext ?_)).mp (hA.bijective.comp (Equiv.sumCongr
      (Equiv.sigmaCongr (ρ.vertex.subtypeEquiv fun v => not_congr hρ.isPoint_iff.symm)
        fun v => (φ v).toEquiv) (ρ.2.2.prodCongr (Equiv.refl _))).bijective)
    rintro (p | p) <;> rfl
  · let E : Equiv.Perm (Fin e × Bool) := ρ.2.2.prodCongr (Equiv.refl _)
    refine (hA.mem_nodePairs z).trans (Iff.symm ?_)
    refine or_congr (ρ.vertex.exists_congr fun v => and_congr (not_congr hρ.isPoint_iff.symm) ?_)
      (or_congr (ρ.vertex.exists_congr fun v => (hρ.label v).exists_congr fun x =>
        E.exists_congr fun s => ?_) (E.exists_congr fun s => E.exists_congr fun t => ?_))
    · rw [← (hφ v).1, ← image_comp, Sym2.map_comp]
    · refine (and_congr_right fun hv => ?_).trans
        (and_congr_left' (not_congr hρ.isPoint_iff.symm))
      rw [(hφ v).2]
      exact and_congr_left' (hρ.getElem?_slots_label hv x (.inl s)).symm
    · have h₁ := hρ.slotVertex (.inl s)
      have h₂ := hρ.slotVertex (.inl t)
      refine and_congr E.injective.ne_iff.symm (and_congr ?_ (and_congr ?_ Iff.rfl))
      · exact (ρ.vertex.apply_eq_iff_eq.symm.trans (by rw [← h₁, ← h₂]; rfl))
      · exact hρ.isPoint_iff.symm.trans (by rw [← h₁]; rfl)
  · rw [hA.mark_curve _ (hρ.label v x) y (mt hρ.isPoint_iff.1 hv)
      ((hρ.getElem?_slots_label hv x (.inr y)).2 hx), (hφ v).2, comp_apply]
  · have h₁ := hρ.slotVertex (.inr y)
    have h₂ := hρ.slotVertex (.inl s)
    refine hA.mark_cover y (ρ.2.2 s.1, s.2) (h₁.trans ((congrArg _ hy).trans h₂.symm)) ?_
    exact h₂ ▸ hρ.isPoint_iff.2 hs

/-- The vertices and covers of the map get their new numbers. -/
theorem hasNumbering {C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v)}
    {C' : ∀ v, StableNodalCurve (Γ'.genus v) (numPoints Γ' m' v)} {f : StableMap g (h + n) d}
    {i : ∀ v, (C' v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier}
    {ν : f.Numbering a b e} (hν : HasNumbering ν Γ' m' C' i j)
    (φ : ∀ v, (C v).carrier → (C' (ρ.vertex v)).carrier) :
    HasNumbering (ρ.1.trans ν.1, ρ.2.1.trans ν.2.1, ρ.2.2.trans ν.2.2) Γ m C
      (fun v => i (ρ.vertex v) ∘ φ v) fun k => j (ρ.2.2 k) := by
  have key {x v} (hx : f.LiesAt x (ν.vertex (ρ.vertex v))) : f.LiesAt x
      (StableMap.Numbering.vertex (ρ.1.trans ν.1, ρ.2.1.trans ν.2.1, ρ.2.2.trans ν.2.2) v) := by
    cases v <;> exact hx
  refine ⟨fun k => hν.cover _, fun s => key ?_, fun v hv x => key ?_⟩
  · rw [← hρ.slotVertex]
    exact hν.ends (ρ.2.2 s.1, s.2)
  · exact hν.curve _ (mt hρ.isPoint_iff.1 hv) _

end IsRenumbering

/-- Every graph can be numbered anew. -/
theorem exists_isRenumbering (ρ : Renumbering a b e) (Γ : FixedGraph g d h a b e)
    (m : Fin n → Fin a ⊕ Fin b) : ∃ Γ' m', IsRenumbering ρ Γ m Γ' m' := by
  refine ⟨⟨Γ.genus ∘ ρ.vertex.symm, fun k => Prod.map ρ.1 ρ.2.1 (Γ.ends (ρ.2.2.symm k)),
    Γ.degree ∘ ρ.2.2.symm, ρ.1 ∘ Γ.leg, ?_, fun k => Γ.degree_pos _, ?_, ?_⟩, ρ.vertex ∘ m,
    fun v => congrArg Γ.genus (ρ.vertex.symm_apply_apply v),
    fun k => congrArg Γ.degree (ρ.2.2.symm_apply_apply k), ?_⟩
  · have key (u v : Fin a ⊕ Fin b) : (∃ k, u = .inl (Γ.ends k).1 ∧ v = .inr (Γ.ends k).2) ↔
        ∃ k, ρ.vertex u = .inl (ρ.1 (Γ.ends (ρ.2.2.symm k)).1) ∧
          ρ.vertex v = .inr (ρ.2.1 (Γ.ends (ρ.2.2.symm k)).2) :=
      ρ.2.2.exists_congr fun k => and_congr (by cases u <;> simp [Renumbering.vertex])
        (by cases v <;> simp [Renumbering.vertex])
    refine (SimpleGraph.Iso.connected_iff ⟨ρ.vertex, fun {u v} => ?_⟩).1 Γ.connected
    simp only [incidenceGraph, SimpleGraph.fromRel_adj, key, ρ.vertex.injective.ne_iff]
    exact Iff.rfl
  · exact (ρ.2.2.symm.sum_comp fun k => (Γ.degree k : ℕ)).trans Γ.degree_sum
  · rw [← Γ.genus_eq]
    exact congrArg (· + e + 1) (ρ.vertex.symm.sum_comp fun v => (Γ.genus v : ℕ))
  · rintro (⟨k, _ | _⟩ | y)
    · simp [slotVertex, Renumbering.slot, Renumbering.vertex]
    · simp [slotVertex, Renumbering.slot, Renumbering.vertex]
    · induction y using Fin.addCases <;>
        simp [slotVertex, Renumbering.slot, Renumbering.vertex]

section

variable {a' b' e' : ℕ} {Γ : FixedGraph g d h a b e} {Γ' : FixedGraph g d h a' b' e'}
  {m : Fin n → Fin a ⊕ Fin b} {m' : Fin n → Fin a' ⊕ Fin b'}
  {hpt : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v}
  {hpt' : ∀ v, IsPoint Γ' m' v → ∃ s, slotVertex Γ' m' (.inl s) = v}
  {x : ∀ v, Moduli (Γ.genus v) (numPoints Γ m v)}
  {x' : ∀ v, Moduli (Γ'.genus v) (numPoints Γ' m' v)}

/-- Two families of curves with the same map are parts of one map. -/
theorem exists_isAssembly_of_glueMap_eq (hx : glueMap hpt x = glueMap hpt' x') :
    ∃ C C' f i j i' j', (fun v => .mk (C v)) = x ∧ (fun v => .mk (C' v)) = x' ∧
      IsAssembly Γ m C f i j ∧ IsAssembly Γ' m' C' f i' j' := by
  obtain ⟨C, rfl⟩ : ∃ C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v),
      (fun v => Moduli.mk (C v)) = x := ⟨fun v => (x v).out, funext fun v => Quot.out_eq _⟩
  obtain ⟨C', rfl⟩ : ∃ C' : ∀ v, StableNodalCurve (Γ'.genus v) (numPoints Γ' m' v),
      (fun v => Moduli.mk (C' v)) = x' := ⟨fun v => (x' v).out, funext fun v => Quot.out_eq _⟩
  obtain ⟨f, i, j, hA⟩ := exists_isAssembly (N := numPoints Γ m) (fun _ hv => (if_neg hv).symm)
    hpt C
  obtain ⟨f', i', j', hA'⟩ := exists_isAssembly (N := numPoints Γ' m')
    (fun _ hv => (if_neg hv).symm) hpt' C'
  obtain ⟨H, hH⟩ := StableMap.toModuli_eq_iff.1
    ((glueMap_mk hpt hA).symm.trans ((congrArg Subtype.val hx).trans (glueMap_mk hpt' hA')))
  exact ⟨C, C', f', _, _, i', j', rfl, rfl, hA.map hH, hA'⟩

/-- The numbers of vertices and covers are those of the map. -/
theorem eq_of_glueMap_eq (hx : glueMap hpt x = glueMap hpt' x') : a = a' ∧ b = b' ∧ e = e' := by
  obtain ⟨C, C', f, i, j, i', j', -, -, hA, hA'⟩ := exists_isAssembly_of_glueMap_eq hx
  obtain ⟨ν, -⟩ := hA.exists_hasNumbering
  obtain ⟨ν', -⟩ := hA'.exists_hasNumbering
  exact ⟨Fin.equiv_iff_eq.1 ⟨ν.1.trans ν'.1.symm⟩, Fin.equiv_iff_eq.1 ⟨ν.2.1.trans ν'.2.1.symm⟩,
    Fin.equiv_iff_eq.1 ⟨ν.2.2.trans ν'.2.2.symm⟩⟩

end

section

variable {Γ Γ' : FixedGraph g d h a b e} {m m' : Fin n → Fin a ⊕ Fin b}
  (hpt : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v)
  (hpt' : ∀ v, IsPoint Γ' m' v → ∃ s, slotVertex Γ' m' (.inl s) = v)

/-- **The same map** is glued from curves with new numbers. -/
theorem glueMap_homeomorph {ρ : Renumbering a b e} (hρ : IsRenumbering ρ Γ m Γ' m')
    (x : ∀ v, Moduli (Γ.genus v) (numPoints Γ m v)) :
    glueMap hpt' (hρ.homeomorph x) = glueMap hpt x := by
  obtain ⟨C, rfl⟩ : ∃ C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v),
      (fun v => Moduli.mk (C v)) = x := ⟨fun v => (x v).out, funext fun v => Quot.out_eq _⟩
  obtain ⟨C', hC'⟩ : ∃ C' : ∀ v, StableNodalCurve (Γ'.genus v) (numPoints Γ' m' v),
      (fun v => Moduli.mk (C' v)) = hρ.homeomorph fun v => .mk (C v) :=
    ⟨fun v => (hρ.homeomorph _ v).out, funext fun v => Quot.out_eq _⟩
  obtain ⟨f, i, j, hA⟩ := exists_isAssembly (N := numPoints Γ' m') (fun _ hv => (if_neg hv).symm)
    hpt' C'
  choose φ hφ using fun v => (relabelModuli_mk_eq_iff _ _).1
    ((hρ.homeomorph_apply _ v).symm.trans (congrFun hC' (ρ.vertex v)).symm)
  rw [← hC']
  exact Subtype.ext ((glueMap_mk hpt' hA).trans (glueMap_mk hpt (hρ.isAssembly hA φ hφ)).symm)

/-- **Two families of curves are glued to the same map** exactly when a renumbering carries one to
the other. -/
theorem glueMap_eq_iff {x : ∀ v, Moduli (Γ.genus v) (numPoints Γ m v)}
    {x' : ∀ v, Moduli (Γ'.genus v) (numPoints Γ' m' v)} :
    glueMap hpt x = glueMap hpt' x' ↔
      ∃ ρ, ∃ hρ : IsRenumbering ρ Γ m Γ' m', hρ.homeomorph x = x' := by
  refine ⟨fun hx => ?_, fun ⟨ρ, hρ, hx⟩ => hx ▸ (glueMap_homeomorph hpt hpt' hρ x).symm⟩
  obtain ⟨C, C', f, i, j, i', j', rfl, rfl, hA, hA'⟩ := exists_isAssembly_of_glueMap_eq hx
  obtain ⟨ν, hν⟩ := hA.exists_hasNumbering
  obtain ⟨ν', hν'⟩ := hA'.exists_hasNumbering
  obtain ⟨ρ, rfl⟩ : ∃ ρ : Renumbering a b e,
      (ρ.1.trans ν'.1, ρ.2.1.trans ν'.2.1, ρ.2.2.trans ν'.2.2) = ν :=
    ⟨(ν.1.trans ν'.1.symm, ν.2.1.trans ν'.2.1.symm, ν.2.2.trans ν'.2.2.symm),
      Prod.ext (Equiv.ext fun k => ν'.1.apply_symm_apply _)
        (Prod.ext (Equiv.ext fun k => ν'.2.1.apply_symm_apply _)
          (Equiv.ext fun k => ν'.2.2.apply_symm_apply _))⟩
  obtain ⟨Γ'', m'', hρ⟩ := exists_isRenumbering ρ⁻¹ Γ' m'
  replace hρ := inv_inv ρ ▸ hρ.symm
  obtain ⟨D, hD⟩ : ∃ D : ∀ v, StableNodalCurve (Γ''.genus v) (numPoints Γ'' m'' v),
      hρ.homeomorph (fun v => .mk (D v)) = fun v => Moduli.mk (C' v) :=
    ⟨fun v => (hρ.homeomorph.symm (fun v => .mk (C' v)) v).out,
      (congrArg _ (funext fun v => Quot.out_eq _)).trans (hρ.homeomorph.apply_symm_apply _)⟩
  choose φ hφ using fun v => (relabelModuli_mk_eq_iff _ _).1
    ((hρ.homeomorph_apply _ v).symm.trans (congrFun hD _))
  have hB := hρ.isAssembly hA' φ hφ
  have hμ := hρ.hasNumbering hν' fun v => (φ v).toEquiv
  obtain ⟨rfl, rfl⟩ := hμ.graph_eq hν hB hA
  refine ⟨_, hρ, hD ▸ congrArg _ (funext fun v => ?_)⟩
  by_cases hv : IsPoint Γ'' m'' v
  · have : Subsingleton (Moduli (Γ''.genus v) (numPoints Γ'' m'' v)) := by
      rw [hA.genus_eq_zero hv, numPoints, if_pos hv]
      exact subsingleton_moduli_zero_three
    exact Subsingleton.elim _ _
  · obtain ⟨ψ, hψ, -⟩ := hν.exists_isNodalIso hμ hA hB hv
    exact mk_eq_mk_iff.2 ⟨ψ, hψ⟩

end

end GromovWitten.FixedMaps
