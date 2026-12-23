import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PairingCore
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
import Mathlib.Data.Fintype.Sort

/-!
# Inner anodyne inclusions of sets of chains of a partially ordered type

A property of sets of elements of a partially ordered type that passes to subsets cuts out a
simplicial subset of the nerve: the chains with that property.  If the chains that have one
property and lack another are paired by inserting or removing a vertex that is neither the
first nor the last one, in a well-founded way, then the corresponding inclusion is inner
anodyne.

## Main definitions and results

* `SSet.chainsWith`: the simplicial subset of chains with a property.
* `SSet.NerveToggle`: the data of a pairing.
* `SSet.NerveToggle.innerAnodyneExtensions`, `SSet.NerveToggle.exists_extension`: the criterion
  and the extension of maps into quasicategories.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

variable {U : Type u} [PartialOrder U]

/-- The chains of a partially ordered type whose vertices have the property `Q`. -/
def chainsWith (Q : Set U → Prop) (hQ : ∀ ⦃A B : Set U⦄, A ⊆ B → Q B → Q A) :
    (nerve U).Subcomplex where
  obj d := {x : (nerve U).obj d | Q (Set.range x.obj)}
  map θ _ hx := hQ (Set.range_comp_subset_range θ.unop.toOrderHom _) hx

/-- A chain has the property when its vertices have it. -/
theorem mem_chainsWith_iff {Q : Set U → Prop} {hQ : ∀ ⦃A B : Set U⦄, A ⊆ B → Q B → Q A}
    {d : SimplexCategoryᵒᵖ} (x : (nerve U).obj d) :
    x ∈ (chainsWith Q hQ).obj d ↔ Q (Set.range x.obj) :=
  Iff.rfl

/-- The simplicial subset of chains is monotone in the property. -/
theorem chainsWith_mono {Q R : Set U → Prop} {hQ : ∀ ⦃A B : Set U⦄, A ⊆ B → Q B → Q A}
    {hR : ∀ ⦃A B : Set U⦄, A ⊆ B → R B → R A} (h : ∀ A, Q A → R A) :
    chainsWith Q hQ ≤ chainsWith R hR :=
  fun _ _ hx => h _ hx

namespace NerveChains

open scoped Classical in
/-- The vertices of a chain, as a finite set. -/
noncomputable def vertices {d : ℕ} (x : (nerve U) _⦋d⦌) : Finset U :=
  Finset.univ.image fun i : Fin (d + 1) => x.obj i

theorem mem_vertices {d : ℕ} {x : (nerve U) _⦋d⦌} {y : U} :
    y ∈ vertices x ↔ ∃ i : Fin (d + 1), x.obj i = y := by
  classical
  simp only [vertices, Finset.mem_image, Finset.mem_univ, true_and]

theorem coe_vertices {d : ℕ} (x : (nerve U) _⦋d⦌) :
    (↑(vertices x) : Set U) = Set.range x.obj := by
  ext y
  exact mem_vertices

theorem card_vertices {d : ℕ} {x : (nerve U) _⦋d⦌} (hx : x ∈ (nerve U).nonDegenerate d) :
    (vertices x).card = d + 1 := by
  classical
  exact (Finset.card_image_of_injective _
    ((PartialOrder.mem_nerve_nonDegenerate_iff_injective x).1 hx)).trans
    (Finset.card_fin _)

theorem isChain_vertices {d : ℕ} (x : (nerve U) _⦋d⦌) :
    IsChain (· ≤ ·) (↑(vertices x) : Set U) := by
  rw [coe_vertices]
  exact Monotone.isChain_range fun a b h => leOfHom (x.map (homOfLE h))

/-- Chains with the same vertices and strictly increasing are equal. -/
theorem ext_of_vertices {d : ℕ} {x y : (nerve U) _⦋d⦌} (hx : x ∈ (nerve U).nonDegenerate d)
    (hy : y ∈ (nerve U).nonDegenerate d) (h : vertices x = vertices y) : x = y := by
  have e : x.obj = y.obj :=
    (((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono x).1 hx).range_inj
      ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono y).1 hy)).1 (by
        rw [← coe_vertices, ← coe_vertices, h])
  exact CategoryTheory.Functor.ext (congrFun e) fun _ _ _ => Subsingleton.elim _ _

/-- A finite chain is the vertex set of a non-degenerate simplex. -/
theorem exists_simplex {s : Finset U} (hs : IsChain (· ≤ ·) (↑s : Set U)) {d : ℕ}
    (hd : s.card = d + 1) :
    ∃ x : (nerve U) _⦋d⦌, x ∈ (nerve U).nonDegenerate d ∧ vertices x = s := by
  classical
  let L : LinearOrder s :=
    { (inferInstance : PartialOrder s) with
      le_total := fun a b => hs.total a.2 b.2
      toDecidableLE := fun _ _ => Classical.propDecidable _ }
  let e : Fin (d + 1) ≃o s := monoEquivOfFin s ((Fintype.card_coe s).trans hd)
  have he : StrictMono fun i => (e i).1 := fun a b h => e.strictMono h
  refine ⟨he.monotone.functor, (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).2 he, ?_⟩
  ext y
  refine mem_vertices.trans ?_
  exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2,
    fun hy => ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩⟩

theorem vertices_δ {d : ℕ} {x : (nerve U) _⦋d + 1⦌}
    (hx : x ∈ (nerve U).nonDegenerate (d + 1)) (i : Fin (d + 2)) [DecidableEq U] :
    vertices ((nerve U).δ i x) = (vertices x).erase (x.obj i) := by
  ext y
  rw [Finset.mem_erase, mem_vertices, mem_vertices]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨fun h => Fin.succAbove_ne i l
      ((PartialOrder.mem_nerve_nonDegenerate_iff_injective x).1 hx h), i.succAbove l, rfl⟩
  · rintro ⟨hne, l, rfl⟩
    obtain rfl | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove i l
    · exact absurd rfl hne
    · exact ⟨l, rfl⟩

theorem δ_mem_nonDegenerate {d : ℕ} {x : (nerve U) _⦋d + 1⦌}
    (hx : x ∈ (nerve U).nonDegenerate (d + 1)) (i : Fin (d + 2)) :
    (nerve U).δ i x ∈ (nerve U).nonDegenerate d := by
  rw [PartialOrder.mem_nerve_nonDegenerate_iff_strictMono] at hx ⊢
  exact fun a b h => hx (Fin.strictMono_succAbove i h)

end NerveChains

open NerveChains

open scoped Classical in
/-- The data of a pairing of the chains that have the property `R` and lack the property `Q`
by a vertex `pivot s` that can be inserted into or removed from such a chain and is neither
first nor last, with a rank that decreases along the faces of a chain with its pivot added. -/
structure NerveToggle (Q R : Set U → Prop) where
  /-- the toggled vertex -/
  pivot : Finset U → U
  /-- the rank -/
  rank : Finset U → ℕ
  comparable : ∀ {s : Finset U}, IsChain (· ≤ ·) (↑s : Set U) → R ↑s → ¬Q ↑s →
    ∀ y ∈ s, y ≤ pivot s ∨ pivot s ≤ y
  exists_lt : ∀ {s : Finset U}, IsChain (· ≤ ·) (↑s : Set U) → R ↑s → ¬Q ↑s →
    ∃ y ∈ s, y < pivot s
  exists_gt : ∀ {s : Finset U}, IsChain (· ≤ ·) (↑s : Set U) → R ↑s → ¬Q ↑s →
    ∃ y ∈ s, pivot s < y
  insert_mem : ∀ {s : Finset U}, IsChain (· ≤ ·) (↑s : Set U) → R ↑s → ¬Q ↑s → pivot s ∉ s →
    R ↑(insert (pivot s) s) ∧ pivot (insert (pivot s) s) = pivot s
  erase_mem : ∀ {s : Finset U}, IsChain (· ≤ ·) (↑s : Set U) → R ↑s → ¬Q ↑s → pivot s ∈ s →
    ¬Q ↑(s.erase (pivot s)) ∧ pivot (s.erase (pivot s)) = pivot s
  rank_lt : ∀ {s t : Finset U}, IsChain (· ≤ ·) (↑t : Set U) → R ↑t → ¬Q ↑t → pivot t ∉ t →
    IsChain (· ≤ ·) (↑s : Set U) → R ↑s → ¬Q ↑s → pivot s ∉ s → pivot t ∈ s →
    s ⊆ insert (pivot t) t → rank s < rank t

namespace NerveToggle

open scoped Classical

variable {Q R : Set U → Prop} {hQ : ∀ ⦃A B : Set U⦄, A ⊆ B → Q B → Q A}
  {hR : ∀ ⦃A B : Set U⦄, A ⊆ B → R B → R A} (T : NerveToggle Q R)

/-- The unpaired form of a missing chain: the one without its pivot. -/
abbrev Index : Type u :=
  {s : Finset U // IsChain (· ≤ ·) (↑s : Set U) ∧ R ↑s ∧ ¬Q ↑s ∧ T.pivot s ∉ s}

variable {T} (s : T.Index)

theorem Index.isChain_insert : IsChain (· ≤ ·) (↑(insert (T.pivot s.1) s.1) : Set U) := by
  rw [Finset.coe_insert]
  exact s.2.1.insert fun y hy _ => (T.comparable s.2.1 s.2.2.1 s.2.2.2.1 y hy).symm

theorem Index.card_pos : 0 < s.1.card :=
  let ⟨y, hy, _⟩ := T.exists_lt s.2.1 s.2.2.1 s.2.2.2.1
  Finset.card_pos.2 ⟨y, hy⟩

theorem Index.card_insert : (insert (T.pivot s.1) s.1).card = s.1.card - 1 + 1 + 1 := by
  rw [Finset.card_insert_of_notMem s.2.2.2.2]
  have := s.card_pos
  omega

/-- The chain with the pivot. -/
noncomputable def Index.simplex : (nerve U) _⦋s.1.card - 1 + 1⦌ :=
  (exists_simplex s.isChain_insert s.card_insert).choose

theorem Index.simplex_mem : s.simplex ∈ (nerve U).nonDegenerate _ :=
  (exists_simplex s.isChain_insert s.card_insert).choose_spec.1

theorem Index.vertices_simplex : vertices s.simplex = insert (T.pivot s.1) s.1 :=
  (exists_simplex s.isChain_insert s.card_insert).choose_spec.2

theorem Index.exists_position : ∃ i, s.simplex.obj i = T.pivot s.1 :=
  mem_vertices.1 (s.vertices_simplex.symm ▸ Finset.mem_insert_self _ _)

/-- The position of the pivot. -/
noncomputable def Index.position : Fin (s.1.card - 1 + 2) :=
  s.exists_position.choose

theorem Index.vertices_δ_simplex : vertices ((nerve U).δ s.position s.simplex) = s.1 := by
  refine (vertices_δ s.simplex_mem s.position).trans ?_
  refine Eq.trans (congrArg₂ Finset.erase s.vertices_simplex s.exists_position.choose_spec) ?_
  exact Finset.erase_insert s.2.2.2.2

theorem Index.simplex_mem_chainsWith : s.simplex ∈ (chainsWith R hR).obj _ := by
  rw [mem_chainsWith_iff, ← coe_vertices, s.vertices_simplex]
  exact (T.insert_mem s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2).1

/-- The chain with the pivot, in the chains with the property `R`. -/
noncomputable def Index.simplexR : (chainsWith R hR : SSet.{u}) _⦋s.1.card - 1 + 1⦌ :=
  ⟨s.simplex, s.simplex_mem_chainsWith⟩

theorem Index.position_ne_zero : s.position ≠ 0 := fun h => by
  obtain ⟨y, hy, hlt⟩ := T.exists_lt s.2.1 s.2.2.1 s.2.2.2.1
  obtain ⟨l, rfl⟩ := mem_vertices.1 (s.vertices_simplex.symm ▸ Finset.mem_insert_of_mem hy)
  have hl : s.simplex.obj s.position ≤ s.simplex.obj l :=
    leOfHom (s.simplex.map (homOfLE (h ▸ Fin.zero_le l)))
  rw [show s.simplex.obj s.position = T.pivot s.1 from s.exists_position.choose_spec] at hl
  exact hlt.not_ge hl

theorem Index.position_ne_last : s.position ≠ Fin.last _ := fun h => by
  obtain ⟨y, hy, hlt⟩ := T.exists_gt s.2.1 s.2.2.1 s.2.2.2.1
  obtain ⟨l, rfl⟩ := mem_vertices.1 (s.vertices_simplex.symm ▸ Finset.mem_insert_of_mem hy)
  have hl : s.simplex.obj l ≤ s.simplex.obj s.position :=
    leOfHom (s.simplex.map (homOfLE (h ▸ Fin.le_last l)))
  rw [show s.simplex.obj s.position = T.pivot s.1 from s.exists_position.choose_spec] at hl
  exact hlt.not_ge hl

variable (T)

/-- Chains in the simplicial subset with the same vertices are equal. -/
theorem mk_eq_mk {d d' : ℕ} {x : (chainsWith R hR : SSet.{u}) _⦋d⦌}
    {y : (chainsWith R hR : SSet.{u}) _⦋d'⦌} (hx : x.1 ∈ (nerve U).nonDegenerate d)
    (hy : y.1 ∈ (nerve U).nonDegenerate d') (h : vertices x.1 = vertices y.1) :
    S.mk x = S.mk y := by
  obtain rfl : d = d' := by
    have := card_vertices hx
    rw [h, card_vertices hy] at this
    omega
  rw [show x = y from Subtype.ext (ext_of_vertices hx hy h)]

variable (hQ hR)

/-- The chains with the property `Q` among those with the property `R`. -/
abbrev base : (chainsWith R hR : SSet.{u}).Subcomplex :=
  (chainsWith Q hQ).preimage (chainsWith R hR).ι

/-- The pairing. -/
noncomputable def pairingCore : (base hQ hR).PairingCore where
  ι := T.Index
  dim s := s.1.card - 1
  simplex s := s.simplexR
  index s := s.position
  nonDegenerate₁ s := (nonDegenerate_iff_of_mono (chainsWith R hR).ι s.simplexR).1 s.simplex_mem
  nonDegenerate₂ s := (nonDegenerate_iff_of_mono (chainsWith R hR).ι _).1
    (δ_mem_nonDegenerate s.simplex_mem _)
  notMem₁ s h := s.2.2.2.1 <| by
    have h' : Q (↑(vertices s.simplex) : Set U) := (coe_vertices s.simplex).symm ▸ h
    rw [s.vertices_simplex] at h'
    exact hQ (by simp) h'
  notMem₂ s h := s.2.2.2.1 <| by
    have h' : Q ↑(vertices (U := U) ((nerve U).δ s.position s.simplex)) :=
      (coe_vertices (U := U) ((nerve U).δ s.position s.simplex)).symm ▸ h
    rwa [s.vertices_δ_simplex] at h'
  injective_type₁' {s t} h := by
    have h' := congrArg
      (fun z : (chainsWith R hR : SSet.{u}).S => vertices z.simplex.1) h
    replace h' : insert (T.pivot s.1) s.1 = insert (T.pivot t.1) t.1 :=
      s.vertices_simplex.symm.trans (h'.trans t.vertices_simplex)
    have hp : T.pivot s.1 = T.pivot t.1 := by
      rw [← (T.insert_mem s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2).2, h',
        (T.insert_mem t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).2]
    apply Subtype.ext
    rw [← Finset.erase_insert s.2.2.2.2, h', hp, Finset.erase_insert t.2.2.2.2]
  injective_type₂' {s t} h := by
    have h' := congrArg
      (fun z : (chainsWith R hR : SSet.{u}).S => vertices z.simplex.1) h
    exact Subtype.ext (s.vertices_δ_simplex.symm.trans (h'.trans t.vertices_δ_simplex))
  type₁_ne_type₂' s t h := by
    have h' := congrArg
      (fun z : (chainsWith R hR : SSet.{u}).S => vertices z.simplex.1) h
    replace h' : insert (T.pivot s.1) s.1 = t.1 :=
      s.vertices_simplex.symm.trans (h'.trans t.vertices_δ_simplex)
    refine t.2.2.2.2 ?_
    rw [← h', (T.insert_mem s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2).2]
    exact Finset.mem_insert_self _ _
  surjective' x := by
    have hnd : x.simplex.1 ∈ (nerve U).nonDegenerate x.dim :=
      (nonDegenerate_iff_of_mono (chainsWith R hR).ι x.simplex).2 x.nonDegenerate
    have hch := isChain_vertices x.simplex.1
    have hxR : R ↑(vertices x.simplex.1) := (coe_vertices x.simplex.1).symm ▸ x.simplex.2
    have hxQ : ¬Q ↑(vertices x.simplex.1) := fun h => x.notMem
      (show Q (Set.range x.simplex.1.obj) from (coe_vertices x.simplex.1) ▸ h)
    by_cases hp : T.pivot (vertices x.simplex.1) ∈ vertices x.simplex.1
    · obtain ⟨h₁, h₂⟩ := T.erase_mem hch hxR hxQ hp
      have hsub : (↑((vertices x.simplex.1).erase (T.pivot (vertices x.simplex.1))) : Set U) ⊆
          ↑(vertices x.simplex.1) := Finset.coe_subset.2 (Finset.erase_subset _ _)
      refine ⟨⟨_, hch.mono hsub, hR hsub hxR, h₁, by rw [h₂]; exact Finset.notMem_erase _ _⟩,
        Or.inl (mk_eq_mk hnd (Index.simplex_mem _) ?_)⟩
      refine Eq.trans ?_ (Index.vertices_simplex _).symm
      simp only [h₂, Finset.insert_erase hp]
    · let s : T.Index := ⟨_, hch, hxR, hxQ, hp⟩
      exact ⟨s, Or.inr (mk_eq_mk hnd (δ_mem_nonDegenerate s.simplex_mem s.position)
        (Index.vertices_δ_simplex s).symm)⟩

theorem isRegular_pairingCore : (T.pairingCore hQ hR).IsRegular := by
  have := Nonsingular.of_mono (chainsWith R hR).ι
  rw [Subcomplex.PairingCore.isRegular_iff_nonempty_weakRankFunction]
  refine ⟨⟨fun s => T.rank s.1, fun {s t} hst hd => ?_⟩⟩
  have hsub : s.1 ⊆ insert (T.pivot t.1) t.1 := by
    intro j hj
    rw [← s.vertices_δ_simplex] at hj
    obtain ⟨l, rfl⟩ := mem_vertices.1 hj
    obtain ⟨f, -, hf⟩ := SSet.N.le_iff_exists_mono.1
      (hst.2.le : ((T.pairingCore hQ hR).type₂ s).toN ≤ ((T.pairingCore hQ hR).type₁ t).toN)
    have e : ((nerve U).δ s.position s.simplex).obj l = t.simplex.obj (f.toOrderHom l) :=
      congrArg (fun z : (chainsWith R hR : SSet.{u}) _⦋s.1.card - 1⦌ => z.1.obj l) hf.symm
    rw [e, ← t.vertices_simplex]
    exact mem_vertices.2 ⟨_, rfl⟩
  refine T.rank_lt t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ?_ hsub
  by_contra hn
  have hst' : s.1 ⊆ t.1 := fun y hy =>
    (Finset.mem_insert.1 (hsub hy)).resolve_left fun e => hn (e ▸ hy)
  refine hst.1 (Subtype.ext (Finset.eq_of_subset_of_card_le hst' ?_))
  have h₁ := s.card_pos
  have h₂ := t.card_pos
  have : s.1.card - 1 = t.1.card - 1 := hd
  omega

theorem isInner_pairingCore : (T.pairingCore hQ hR).IsInner where
  ne_zero s := s.position_ne_zero
  ne_last s := s.position_ne_last

include T in
/-- The inclusion of the chains with the property `Q` in those with the property `R` is inner
anodyne when a toggle pairs the others. -/
theorem innerAnodyneExtensions : SSet.innerAnodyneExtensions (base hQ hR).ι := by
  have := T.isRegular_pairingCore hQ hR
  have := T.isInner_pairingCore hQ hR
  exact (T.pairingCore hQ hR).pairing.innerAnodyneExtensions

include T in
/-- A map into a quasicategory on the chains with the property `Q` extends to those with the
property `R`. -/
theorem exists_extension {W : SSet.{u}} [Quasicategory W]
    (hle : chainsWith Q hQ ≤ chainsWith R hR) (f : (chainsWith Q hQ : SSet.{u}) ⟶ W) :
    ∃ g : (chainsWith R hR : SSet.{u}) ⟶ W, Subcomplex.homOfLE hle ≫ g = f := by
  let toQ : ((base hQ hR : (chainsWith R hR : SSet.{u}).Subcomplex) : SSet.{u}) ⟶
      (chainsWith Q hQ : SSet.{u}) :=
    Subcomplex.lift ((base hQ hR).ι ≫ (chainsWith R hR).ι) (by
      rintro d _ ⟨x, rfl⟩
      exact x.2)
  obtain ⟨g, hg⟩ := InfinityCat.exists_inner_extension (T.innerAnodyneExtensions hQ hR)
    (toQ ≫ f)
  refine ⟨g, ?_⟩
  ext d x
  exact congrArg (fun φ => φ.app d ⟨⟨x.1, hle d x.2⟩, x.2⟩) hg

end NerveToggle

end SSet
