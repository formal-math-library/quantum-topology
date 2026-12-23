/-
Left-orderable groups of graph manifolds act on the line.
-/
import Canon.Lemmas.OrderedGroup.Cone
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeAction
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeOrder
import Canon.Lemmas.FurtherProofs.GraphManifold.LineAction

/-!
# Left-orderable groups of graph manifolds act on the line

A left order of the group of a reduced closed tree gives an action on the line for which some point
is moved by all elements except `1`.  The fibres of the pairs of pants times the circle and the
cores of the solid tori are not `1`, since the tori between the pieces are incompressible.

## Main results

* `GraphManifold.IsPartialNode.injective_of_mem`: the groups of the trees at a node are mapped
  injectively.
* `GraphManifold.Code.IsGroup.acts`: the action for a tree with a boundary torus.
* `GraphManifold.ClosedCode.IsGroup.exists_acts`: the action.
-/

open Function Group Monoid

universe u

namespace FurtherProofs.GraphManifold

/-! ### Injective maps -/

section Partial

variable {A : Fin 3 → Gluing} {S : Fin 3 → Type u} [∀ i, Group (S i)] {f : ∀ i, Lattice →* S i}
  {E F : Set (Fin 3)} {G : Type u} [Group G] {p : PantsGroup →* G} {k : ∀ i, S i →* G}

/-- The tori that carry no solid torus stay incompressible if groups with incompressible tori are
attached. -/
theorem IsPartialNode.injective (hA : ∀ i ∈ F, IsExceptional (A i).meridian)
    (hF : ∀ i ∈ F, Code.solid.IsGroup (S i) (f i)) (hE : ∀ i ∈ E, i ∉ F ∧ Injective (f i))
    (h : IsPartialNode A f (E ∪ F) p k) : ∀ i ∉ F, Injective (p.comp (peripheral i)) := by
  induction E, E.toFinite using Set.Finite.induction_on generalizing G with
  | empty =>
    rw [Set.empty_union] at h
    exact fun i hi => (h.isFilled hF).injective hA hi
  | @insert i E hi _ ih =>
    obtain ⟨G₀, _, p₀, k₀, h₀⟩ := exists_isPartialNode A f (E ∪ F)
    rw [Set.insert_union] at h
    obtain ⟨hiF, hif⟩ := hE i (Set.mem_insert _ _)
    obtain ⟨κ, rfl, hκ⟩ := h.exists_isAmalgam (fun h => h.elim hi hiF) h₀
    have h1 := ih (fun j hj => hE j (Set.mem_insert_of_mem _ hj)) h₀
    exact fun j hj => (hκ.injective ((h1 i hiF).comp (A i).hom_injective) hif).1.comp (h1 j hj)

/-- The groups that are attached along incompressible tori are mapped injectively. -/
theorem IsPartialNode.injective_of_mem (hA : ∀ i ∈ F, IsExceptional (A i).meridian)
    (hF : ∀ i ∈ F, Code.solid.IsGroup (S i) (f i)) (hE : ∀ i ∈ E, i ∉ F ∧ Injective (f i))
    (h : IsPartialNode A f (E ∪ F) p k) {i : Fin 3} (hi : i ∈ E) : Injective (k i) := by
  obtain ⟨G₀, _, p₀, k₀, h₀⟩ := exists_isPartialNode A f (E \ {i} ∪ F)
  rw [← Set.insert_sdiff_self_of_mem hi, Set.insert_union] at h
  obtain ⟨κ, -, hκ⟩ := h.exists_isAmalgam (by simp [(hE i hi).1]) h₀
  exact (hκ.injective ((IsPartialNode.injective hA hF (fun j hj => hE j hj.1) h₀ i (hE i hi).1).comp
    (A i).hom_injective) (hE i hi).2).2

end Partial

/-! ### Countable groups -/

/-- Amalgams of countable groups are countable. -/
theorem IsAmalgam.countable {C : Type*} {S T G : Type u} [Group C] [Group S] [Group T] [Group G]
    {f : C →* S} {g : C →* T} {k : S →* G} {l : T →* G} (h : IsAmalgam f g k l) [Countable S]
    [Countable T] : Countable G := by
  let q := Coprod.lift k l
  have hk (x : S) : k x ∈ q.range := ⟨.inl x, Coprod.lift_apply_inl ..⟩
  have hl (x : T) : l x ∈ q.range := ⟨.inr x, Coprod.lift_apply_inr ..⟩
  obtain ⟨a, ⟨h1, h2⟩, -⟩ := h.existsUnique q.range (k.codRestrict _ hk) (l.codRestrict _ hl)
    (MonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun h.comp_eq x))
  have h3 : q.range.subtype.comp a = MonoidHom.id G := (h.existsUnique G k l h.comp_eq).unique
    ⟨by rw [MonoidHom.comp_assoc, h1]; rfl, by rw [MonoidHom.comp_assoc, h2]; rfl⟩ ⟨rfl, rfl⟩
  have : Countable (FreeMonoid (S ⊕ T)) := inferInstanceAs (Countable (List _))
  have : Countable (Coprod S T) := Coprod.mk_surjective.countable
  refine Surjective.countable (f := q) fun x => ?_
  obtain ⟨y, hy⟩ := (a x).2
  exact ⟨y, hy.trans (DFunLike.congr_fun h3 x)⟩

/-- The groups of trees are countable. -/
theorem Code.IsGroup.countable {c : Code} {G : Type u} [Group G] {ψ : Lattice →* G}
    (h : c.IsGroup G ψ) : Countable G := by
  induction c generalizing G with
  | solid =>
    obtain ⟨e, -⟩ := h
    exact e.surjective.countable
  | node A s B t hs ht =>
    obtain ⟨p, -, hp⟩ := h.isNodeGroup
    refine hp.induction (motive := fun W _ _ => Countable W) (fun W _ p hp => ?_)
      fun i s' hi _ W S W' _ _ _ p f k l _ hS h => ?_
    · have : Countable (FreeGroup (Fin 2)) := inferInstanceAs (Countable (Quot _))
      exact hp.surjective.countable
    · have : Countable S := by
        fin_cases i <;> cases hi
        exacts [hs hS, ht hS]
      exact h.countable

/-! ### Actions -/

variable {A : Fin 3 → Gluing} {c : Fin 3 → Option Code} {G : Type u} [Group G] {p : PantsGroup →* G}
  {Φ : G →* (ℝ ≃o ℝ)} {x : ℝ}

/-- The fibre is not `1` if one of the tori is incompressible. -/
theorem fibre_ne_one {i : Fin 3} (h : Injective (p.comp (peripheral i))) :
    p (1, .ofAdd 1) ≠ 1 := fun h1 => by
  have h2 : p.comp (peripheral i) (.ofAdd ![0, 1]) = 1 := by simpa [peripheral] using h1
  simpa using congrFun (congrArg Multiplicative.toAdd ((map_eq_one_iff _ h).1 h2)) 1

/-- If a point is moved by all elements of the group of a node except `1`, and the fibre is not `1`,
then the groups of the trees act. -/
theorem IsNodeGroup.acts (h : IsNodeGroup A c G p) (hc : IsReducedAt A c)
    (hx : ∀ g ≠ 1, Φ g x ≠ x) (hp : p (1, .ofAdd 1) ≠ 1)
    (ih : ∀ i, ∀ t ∈ c i, t ≠ .solid → ∀ (S : Type u) [Group S] (f : Lattice →* S)
      (Ψ : S →* (ℝ ≃o ℝ)), t.IsGroup S f → (∀ g ≠ 1, Ψ g x ≠ x) → t.Acts (Ψ.comp f) x)
    (i : Fin 3) (t : Code) (hi : t ∈ c i) :
    t.Acts (((Φ.comp p).comp (peripheral i)).comp (A i).hom) x := by
  obtain ⟨S, _, f, k, hS, hcS, hk, hu⟩ := h
  have hki := hk i (by simp [Option.mem_def.1 hi])
  have hΦ : ((Φ.comp p).comp (peripheral i)).comp (A i).hom = (Φ.comp (k i)).comp (f i) :=
    (congrArg Φ.comp hki).symm
  rw [hΦ]
  by_cases ht : t = .solid
  · subst ht
    obtain ⟨e, he⟩ := hcS i _ hi
    refine ⟨by simp [he], hx _ fun h1 => hp ?_⟩
    -- if the core is `1`, so is the fibre
    obtain ⟨v, hv⟩ := (A i).hom_surjective (.ofAdd ![0, 1])
    have h2 : k i (f i v) = 1 := by
      have h3 : f i v = f i (.ofAdd ![0, 1]) ^ v.toAdd 1 := by
        rw [← map_zpow, he, he]
        simp
      rw [h3, map_zpow, h1, one_zpow]
    have h4 := (DFunLike.congr_fun hki v).symm.trans h2
    rw [MonoidHom.comp_apply, hv] at h4
    simpa [peripheral] using h4
  · let D : Set (Fin 3) := {j | c j ≠ none}
    have hD : D \ solidSlots c ∪ solidSlots c = D :=
      Set.sdiff_union_of_subset fun j hj h => Option.some_ne_none _ (hj.symm.trans h)
    have h1 : IsPartialNode A f (D \ solidSlots c ∪ solidSlots c) p k := by
      rw [hD]
      refine ⟨hk, fun j hj => MonoidHom.ext fun y => ?_, fun H _ p' k' hk' _ => hu H p' k' hk'⟩
      have := hS j (not_not.1 hj)
      rw [Subsingleton.elim y 1, map_one, map_one]
    have h2 : Injective (k i) := h1.injective_of_mem hc.isExceptional (fun j hj => hcS j _ hj)
      (fun j hj => by
        obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hj.1
        exact ⟨hj.2, (hcS j s hs).injective (hc j s hs).1
          fun h => hj.2 (hs.trans (congrArg some h))⟩)
      ⟨by simp [D, Option.mem_def.1 hi], fun h => ht (Option.some_injective _ (hi.symm.trans h))⟩
    exact ih i t hi ht _ _ _ (hcS i t hi) fun g hg => hx _ ((map_ne_one_iff _ h2).2 hg)

/-- If a point is moved by all elements of the group of a reduced tree with a node except `1`, then
the groups of its pieces act. -/
theorem Code.IsGroup.acts {c : Code} (hc : c.IsReduced) (h0 : c ≠ .solid) {ψ : Lattice →* G}
    (hG : c.IsGroup G ψ) (hx : ∀ g ≠ 1, Φ g x ≠ x) : c.Acts (Φ.comp ψ) x := by
  induction c generalizing G with
  | solid => exact absurd rfl h0
  | node A s B t hs ht =>
    have hinj := hG.injective hc h0
    obtain ⟨p, rfl, hp⟩ := hG.isNodeGroup
    have hfib := fibre_ne_one hinj
    have h1 := hp.acts hc.isReducedAt hx hfib fun i s' hi h S _ f Ψ hf hΨ => by
      fin_cases i <;> cases hi
      exacts [hs hc.2.1 h hf hΨ, ht hc.2.2.2 h hf hΨ]
    exact ⟨Φ.comp p, rfl, hx _ hfib, h1 1 s rfl, h1 2 t rfl⟩

/-- **The group of a reduced closed tree acts on the line** if it is left-orderable, so that the
fibres of all pairs of pants times the circle and the cores of all solid tori move one point. -/
theorem ClosedCode.IsGroup.exists_acts {c : ClosedCode} (hG : c.IsGroup G) (hc : c.IsReduced)
    [Finite (Abelianization G)] [Nontrivial G] (h : LeftOrderable G) :
    ∃ (ρ : Lattice →* (ℝ ≃o ℝ)) (x : ℝ), c.left.Acts ρ x ∧
      c.right.Acts (ρ.comp c.gluing.hom) x := by
  obtain ⟨L, C, r⟩ := c
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · obtain rfl : L = .solid := h1
    obtain rfl : r = .solid := h2
    exact absurd ⟨‹_›, h⟩ (finite_not_leftOrderable_solid hG).1
  obtain _ | ⟨A, s, B, t⟩ := L
  · exact absurd rfl h1
  have hcount : Countable G := by
    obtain ⟨S, T, _, _, f, g, k, l, hS, hT, hkl, hu⟩ := hG
    have := hS.countable
    have := hT.countable
    exact IsAmalgam.countable (f := f.comp C.hom) (g := g) ⟨hkl, hu⟩
  obtain ⟨p, hp⟩ := hG.isNodeGroup
  obtain ⟨P, hP⟩ := exists_isPositiveCone h
  obtain ⟨Φ, x, hΦ⟩ := exists_orderIso_of_isPositiveCone hP
  have hx : ∀ g ≠ 1, Φ g x ≠ x := fun g hg h5 => by
    rcases (hP.2.2.2 g).resolve_left hg with h6 | h6
    · exact (hΦ g h6).ne' h5
    · refine (hΦ _ h6).ne' ?_
      rw [map_inv]
      exact (Φ g).symm_apply_eq.2 h5.symm
  have hred : IsReducedAt ![C, A, B] ![some r, some s, some t] := fun i s' hi => by
    fin_cases i <;> cases hi
    · exact ⟨h4, h3⟩
    · exact ⟨h2.2.1, h2.1⟩
    · exact ⟨h2.2.2.2, h2.2.2.1⟩
  have hfib : p (1, .ofAdd 1) ≠ 1 := fun h5 => by
    -- all trees are solid tori, since the other tori are incompressible
    have hm (j : Fin 3) : ![some r, some s, some t] j = some .solid := by_contra fun hj =>
      fibre_ne_one (hp.injective hred
        (fun i t' hi ht' S _ f hf => hf.injective (hred i t' hi).1 ht') j hj) h5
    have hV : IsFilled (solidSlots ![some r, some s, some t])
        (fun i => (![C, A, B] i).meridian) p :=
      hp.induction (motive := fun _ _ p => IsFilled _ (fun i => (![C, A, B] i).meridian) p)
        (fun _ _ _ h => h) fun i s' hi hs' => absurd (Option.some.inj (hi.symm.trans (hm i))) hs'
    have h6 (n : ℤ) : p (1, .ofAdd n) = 1 := by
      have h7 : ((1, .ofAdd n) : PantsGroup) = (1, .ofAdd 1) ^ n := by simp [← ofAdd_zsmul]
      rw [h7, map_zpow, h5, one_zpow]
    -- so their meridians make the boundary circles torsion elements
    have hw (j : Fin 3) : p (boundaryWord j, 1) = 1 := by
      obtain ⟨lt, _, hlt⟩ := h
      set v := (![C, A, B] j).meridian
      have h7 : p (peripheral j v) = 1 :=
        hV.ker_eq.ge (Subgroup.subset_normalClosure ⟨j, hm j, rfl⟩)
      have h8 : peripheral j v = (boundaryWord j, 1) ^ v.toAdd 0 * (1, .ofAdd (v.toAdd 1)) := by
        simp [peripheral]
      rw [h8, map_mul, h6, mul_one, map_zpow, ← pow_natAbs_eq_one] at h7
      have h9 : 2 ≤ |v.toAdd 0| := (hred.isExceptional j (hm j)).2
      exact LeftInvariantOrder.eq_one_of_pow_eq_one hlt (by grind) h7
    have h7 : p.comp (.inl _ _) = 1 := FreeGroup.ext_hom _ _ fun j => by
      fin_cases j
      exacts [hw 1, hw 2]
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    obtain ⟨⟨a, b⟩, rfl⟩ := hV.surjective g
    refine hg ?_
    rw [← Prod.fst_mul_snd (a, b), map_mul]
    exact (congrArg₂ _ (DFunLike.congr_fun h7 a) (h6 b.toAdd)).trans (one_mul 1)
  have h5 := hp.acts hred hx hfib fun i t' hi ht' S _ f Ψ hf hΨ => hf.acts (hred i t' hi).1 ht' hΨ
  exact ⟨(Φ.comp p).comp (peripheral 0), x, ⟨Φ.comp p, rfl, hx _ hfib, h5 1 s rfl, h5 2 t rfl⟩,
    h5 0 r rfl⟩

end FurtherProofs.GraphManifold
