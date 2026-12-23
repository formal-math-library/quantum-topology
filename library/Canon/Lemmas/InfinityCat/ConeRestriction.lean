import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.ConeCylinder
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Restriction of coCartesian sections from a cone to its base

Let `P◁` be a category `P` with an initial object adjoined and `q : X ⟶ S` an inner fibration.
A cone `nerve P◁ ⟶ X` is a limit cone relative to `q` when the boundaries of joins `Δ[n] ⋆ P`
that end in it fill over `S`.  If every coCartesian section over `P◁` is a limit cone and every
coCartesian section over `P` extends to one over `P◁`, restriction from the former to the
latter is a trivial fibration.  For `P` the simplex category this is the criterion for a
category to be the limit of a cosimplicial diagram of categories.

## Main definitions and results

* `InfinityCat.ConeCylinder.IsLimitCone`
* `InfinityCat.ConeCylinder.exists_extension`
* `InfinityCat.ConeCylinder.exists_restriction_trivialFibration`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MorphismProperty

namespace InfinityCat.ConeCylinder

variable (P : Type u) [Category.{v} P] (m : ℕ)

/-- The map of nerves of the inclusion of `P` into `P◁`. -/
abbrev inclMap : nerve P ⟶ nerve (WithInitial P) :=
  nerveMap WithInitial.incl

/-- The chains whose objects of `P` all lie at the last level: the join `Δ[m] ⋆ P`. -/
def join : (nerve (WithInitial P × Fin (m + 1))).Subcomplex where
  obj _ := {x | ∀ i, ((x : ComposableArrows _ _).obj i).1 ≠ .star →
    ((x : ComposableArrows _ _).obj i).2 = Fin.last m}
  map θ x hx i := hx ((SimplexCategory.toCat.map θ.unop).toFunctor.obj i)

/-- The boundary of the join: its chains that miss some level at the cone point. -/
abbrev joinBoundary : (join P m : SSet.{max u v}).Subcomplex :=
  (punctured P m).preimage (join P m).ι

/-- The cone at the last level, in the cylinder. -/
abbrev lastSlice : nerve (WithInitial P) ⟶ nerve (WithInitial P × Fin (m + 1)) :=
  nerveMap ((𝟭 (WithInitial P)).prod' ((Functor.const _).obj (Fin.last m)))

/-- The last slice misses the first of at least two levels. -/
theorem range_lastSlice_le : Subcomplex.range (lastSlice P (m + 1)) ≤ base P (m + 1) := by
  rintro n _ ⟨x, rfl⟩
  exact Or.inr ⟨0, fun i h => Nat.succ_ne_zero m (congrArg Fin.val (show Fin.last (m + 1) = 0 from h))⟩

/-- The last slice of a positive number of levels, in the base. -/
noncomputable def lastSliceBase : nerve (WithInitial P) ⟶ (base P (m + 1) : SSet.{max u v}) :=
  Subcomplex.lift _ (range_lastSlice_le P m)

/-- The last slice lies in the join. -/
theorem range_lastSlice_le_join : Subcomplex.range (lastSlice P m) ≤ join P m := by
  rintro n _ ⟨x, rfl⟩ i _
  rfl

/-- The last slice of a positive number of levels, in the boundary of the join. -/
noncomputable def lastSliceJoin :
    nerve (WithInitial P) ⟶ (joinBoundary P (m + 1) : SSet.{max u v}) :=
  Subcomplex.lift (Subcomplex.lift _ (range_lastSlice_le_join P (m + 1))) (by
    rintro n _ ⟨x, rfl⟩
    exact base_le_punctured n (range_lastSlice_le P m n ⟨x, rfl⟩))

variable {P m} {X S : SSet.{max u v}}

/-- A cone in `X` is a limit cone relative to `q : X ⟶ S` if every boundary of a join that ends
in it fills over every given join in `S`. -/
def IsLimitCone (q : X ⟶ S) (c : nerve (WithInitial P) ⟶ X) : Prop :=
  ∀ (n : ℕ) (σ : (joinBoundary P (n + 1) : SSet.{max u v}) ⟶ X)
    (τ : (join P (n + 1) : SSet.{max u v}) ⟶ S),
    σ ≫ q = (joinBoundary P (n + 1)).ι ≫ τ → lastSliceJoin P n ≫ σ = c →
      ∃ F : (join P (n + 1) : SSet.{max u v}) ⟶ X, (joinBoundary P (n + 1)).ι ≫ F = σ ∧ F ≫ q = τ

/-- Every chain misses a level at the cone point or lies in the join. -/
theorem punctured_sup_join : punctured P m ⊔ join P m = ⊤ := by
  refine le_antisymm le_top fun n x _ => ?_
  by_cases h : x ∈ (punctured P m).obj n
  · exact Or.inl h
  · refine Or.inr fun i hi => ?_
    change ¬ ∃ l, ∀ j, (x : ComposableArrows _ _).obj j ≠ (.star, l) at h
    push_neg at h
    obtain ⟨c, hc⟩ := h (Fin.last m)
    refine le_antisymm (Fin.le_last _) ?_
    rcases le_total c i with hci | hic
    · exact (congrArg Prod.snd hc).symm.le.trans (level_mono _ hci)
    · exact absurd (fst_eq_star _ hic (congrArg Prod.fst hc)) hi

/-- A map on the base whose last slice is a limit cone extends over the cylinder. -/
theorem exists_extension {q : X ⟶ S} [InnerFibration q]
    (u₀ : (base P (m + 1) : SSet.{max u v}) ⟶ X)
    (v₀ : nerve (WithInitial P × Fin (m + 2)) ⟶ S) (w : u₀ ≫ q = (base P (m + 1)).ι ≫ v₀)
    (hlim : IsLimitCone q (lastSliceBase P m ≫ u₀)) :
    ∃ F : nerve (WithInitial P × Fin (m + 2)) ⟶ X,
      (base P (m + 1)).ι ≫ F = u₀ ∧ F ≫ q = v₀ := by
  let j : (relBase P (m + 1) : SSet.{max u v}) ⟶ (base P (m + 1) : SSet.{max u v}) :=
    Subcomplex.lift ((relBase P (m + 1)).ι ≫ (punctured P (m + 1)).ι) (by
      rintro n _ ⟨x, rfl⟩
      exact x.2)
  have hA : CommSq (j ≫ u₀) (relBase P (m + 1)).ι q ((punctured P (m + 1)).ι ≫ v₀) :=
    ⟨by rw [Category.assoc, w]; rfl⟩
  have hq : innerFibrations q := InnerFibration.mem
  have := innerAnodyne_base (P := P) (m := m + 1) q hq
  let u₁ := hA.lift
  let σ : (joinBoundary P (m + 1) : SSet.{max u v}) ⟶ X :=
    Subcomplex.lift ((joinBoundary P (m + 1)).ι ≫ (join P (m + 1)).ι) (by
      rintro n _ ⟨x, rfl⟩
      exact x.2) ≫ u₁
  have hσ : σ ≫ q = (joinBoundary P (m + 1)).ι ≫ (join P (m + 1)).ι ≫ v₀ := by
    rw [Category.assoc, hA.fac_right]; rfl
  have hbase : ∀ d (x : (base P (m + 1) : SSet.{max u v}).obj d),
      u₁.app d ⟨x.1, base_le_punctured d x.2⟩ = u₀.app d x := fun d x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hA.fac_left d)
      ⟨⟨x.1, base_le_punctured d x.2⟩, x.2⟩
  have hlast : lastSliceJoin P m ≫ σ = lastSliceBase P m ≫ u₀ := by
    ext d x
    exact hbase d ((lastSliceBase P m).app d x)
  obtain ⟨u₂, hu₂, hu₂'⟩ := hlim m σ _ hσ hlast
  obtain ⟨G, hG₁, hG₂⟩ := exists_map_on_union (punctured P (m + 1)).ι (join P (m + 1)).ι u₁ u₂
    fun d a b h => by
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      obtain rfl : a = b := h
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hu₂ d) ⟨⟨a, hb⟩, ha⟩).symm
  have hmem : ∀ d (x : (nerve (WithInitial P × Fin (m + 2))).obj d),
      x ∈ (Subcomplex.range (punctured P (m + 1)).ι ⊔ Subcomplex.range (join P (m + 1)).ι).obj d :=
    fun d x => by
      have : x ∈ (punctured P (m + 1) ⊔ join P (m + 1)).obj d := by
        rw [punctured_sup_join]; exact Set.mem_univ x
      exact this.imp (fun h => ⟨⟨x, h⟩, rfl⟩) fun h => ⟨⟨x, h⟩, rfl⟩
  refine ⟨Subcomplex.lift (𝟙 _) (fun d x _ => hmem d x) ≫ G, ?_, ?_⟩
  · ext d x
    exact (hG₁ d ⟨x.1, base_le_punctured d x.2⟩ (hmem d x.1)).trans (hbase d x)
  · ext d x
    have : x ∈ (punctured P (m + 1) ⊔ join P (m + 1)).obj d := by
        rw [punctured_sup_join]; exact Set.mem_univ x
    rcases this with h | h
    · exact (congrArg (q.app d) (hG₁ d ⟨x, h⟩ (hmem d x))).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hA.fac_right d) ⟨x, h⟩)
    · exact (congrArg (q.app d) (hG₂ d ⟨x, h⟩ (hmem d x))).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hu₂' d) ⟨x, h⟩)

variable (P m)

/-- The product of the nerve of `P◁` with a simplex is the nerve of the product. -/
noncomputable def cylinderIso :
    nerve (WithInitial P) ⊗ Δ[m] ≅ nerve (WithInitial P × Fin (m + 1)) where
  hom :=
    { app := fun n => ↾fun σt =>
        σt.1.prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv σt.2)).toFunctor
      naturality := fun n k φ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
  inv :=
    { app := fun n => ↾fun ρ => (ρ ⋙ CategoryTheory.Prod.fst _ _,
        stdSimplex.objEquiv.symm
          (SimplexCategory.Hom.mk (ρ ⋙ CategoryTheory.Prod.snd _ _).toOrderHom))
      naturality := fun n k φ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
  hom_inv_id := by
    ext n ⟨σ, t⟩
    · rfl
    · apply stdSimplex.objEquiv.injective
      ext i
      rfl
  inv_hom_id := by
    ext n ρ
    rfl

instance : Mono (inclMap P : nerve P ⟶ nerve (WithInitial P)) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ => (mono_iff_injective _).2 fun a b h => by
    have hobj : ∀ i, a.obj i = b.obj i := fun i =>
      WithInitial.of.inj (congrArg (fun F : ComposableArrows _ _ => F.obj i) h)
    refine CategoryTheory.Functor.ext hobj fun i j f => WithInitial.incl.map_injective ?_
    have := Functor.congr_hom h f
    simp only [Functor.map_comp, eqToHom_map]
    exact this

variable {P}

/-- A chain of `P◁` that avoids the cone point comes from `P`. -/
theorem exists_inclMap_app {d : SimplexCategoryᵒᵖ} (x : (nerve (WithInitial P)).obj d)
    (hx : ∀ i, (x : ComposableArrows _ _).obj i ≠ .star) :
    ∃ y, (inclMap P).app d y = x := by
  have h : ∀ i, ∃ p, (x : ComposableArrows _ _).obj i = .of p := fun i => by
    rcases hi : (x : ComposableArrows _ _).obj i with p | _
    · exact ⟨p, rfl⟩
    · exact absurd hi (hx i)
  choose p hp using h
  let x' : ComposableArrows (WithInitial P) d.unop.len := x
  have hp' : ∀ i, x'.obj i = WithInitial.incl.obj (p i) := hp
  let y : (nerve P).obj d :=
    { obj := p
      map := fun {i j} f => WithInitial.incl.preimage
        (eqToHom (hp' i).symm ≫ x'.map f ≫ eqToHom (hp' j))
      map_id := fun i => WithInitial.incl.map_injective (by
        rw [Functor.map_preimage, x'.map_id, WithInitial.incl.map_id, Category.id_comp, eqToHom_trans,
          eqToHom_refl])
      map_comp := fun f g => WithInitial.incl.map_injective (by
        simp only [Functor.map_preimage, CategoryTheory.Functor.map_comp, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]) }
  refine ⟨y, CategoryTheory.Functor.ext (fun i => (hp i).symm) fun i j f => ?_⟩
  exact WithInitial.incl.map_preimage _

variable (P)

/-- The base, in the product of the nerve of `P◁` with a simplex. -/
noncomputable abbrev baseProd : (nerve (WithInitial P) ⊗ Δ[m] : SSet.{max u v}).Subcomplex :=
  (base P m).preimage (cylinderIso P m).hom

/-- The base consists of the product with the boundary and the product of `P` with the simplex. -/
theorem baseProd_le_union :
    baseProd P m ≤ Subcomplex.range (nerve (WithInitial P) ◁ ∂Δ[m].ι) ⊔
      Subcomplex.range (inclMap P ▷ (Δ[m] : SSet.{max u v})) := by
  rintro d ⟨a, t⟩ (h | ⟨l, hl⟩)
  · obtain ⟨y, hy⟩ := exists_inclMap_app a h
    exact Or.inr ⟨(y, t), Prod.ext hy rfl⟩
  · refine Or.inl ⟨(a, ⟨t, fun hs => ?_⟩), rfl⟩
    obtain ⟨i, hi⟩ := hs l
    exact hl i hi

/-- A vertex of a simplex of positive dimension lies in the boundary. -/
theorem vertex_mem_boundary (n : ℕ) (y : (Δ[n + 1] : SSet.{u}) _⦋0⦌) :
    y ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
  rw [boundary_obj_eq_univ 0 (n + 1) n.succ_pos]
  exact Set.mem_univ y

variable {P}
variable {Z : SSet.{max u v}} {q : X ⟶ S} {g : nerve (WithInitial P) ⊗ Z ⟶ S}

variable (q g) in
/-- Restriction of coCartesian sections from `P◁` to `P`. -/
theorem exists_restriction :
    ∃ r : (coCartesianSections q g : SSet.{max u v}) ⟶
        (coCartesianSections q (inclMap P ▷ Z ≫ g) : SSet.{max u v}),
      MonoidalClosed.uncurry (r ≫ (coCartesianSections q (inclMap P ▷ Z ≫ g)).ι ≫ fst _ _) =
          inclMap P ▷ (coCartesianSections q g : SSet.{max u v}) ≫
            MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _) ∧
        r ≫ (coCartesianSections q (inclMap P ▷ Z ≫ g)).ι ≫ snd _ _ =
          (coCartesianSections q g).ι ≫ snd _ _ := by
  refine exists_hom_coCartesianFamilies _ _ ?_ fun e y => ?_
  · rw [Category.assoc, ← Category.id_comp ((coCartesianSections q g).ι ≫ fst _ _),
      uncurry_coCartesianFamilies_comp, Category.id_comp, ← whisker_exchange_assoc]
  · have := isCoCartesianEdge_uncurry_coCartesianFamilies
      (𝟙 (coCartesianSections q g : SSet.{max u v})) ((inclMap P).app _ e) y
    rwa [Category.id_comp] at this

/-- The filling against the boundary of a simplex of positive dimension. -/
theorem exists_family_filler [InnerFibration q]
    (hlim : ∀ k : (coCartesianSections q g : SSet.{max u v}) _⦋0⦌,
      IsLimitCone q ((homVertexEquiv _ X).symm k.1.1))
    (k : (∂Δ[m + 1] : SSet.{max u v}) ⟶ (coCartesianSections q g : SSet.{max u v}))
    (u' : nerve P ⊗ Δ[m + 1] ⟶ X) (c : Δ[m + 1] ⟶ Z)
    (hu' : u' ≫ q = nerve P ◁ c ≫ inclMap P ▷ Z ≫ g)
    (hk : k ≫ (coCartesianSections q g).ι ≫ snd _ _ = ∂Δ[m + 1].ι ≫ c)
    (hku : inclMap P ▷ (∂Δ[m + 1] : SSet.{max u v}) ≫
        MonoidalClosed.uncurry (k ≫ (coCartesianSections q g).ι ≫ fst _ _) =
      nerve P ◁ ∂Δ[m + 1].ι ≫ u') :
    ∃ h : Δ[m + 1] ⟶ (coCartesianSections q g : SSet.{max u v}), ∂Δ[m + 1].ι ≫ h = k ∧
      inclMap P ▷ Δ[m + 1] ≫
          MonoidalClosed.uncurry (h ≫ (coCartesianSections q g).ι ≫ fst _ _) = u' ∧
        h ≫ (coCartesianSections q g).ι ≫ snd _ _ = c := by
  let u := MonoidalClosed.uncurry (k ≫ (coCartesianSections q g).ι ≫ fst _ _)
  have : Mono (nerve (WithInitial P) ◁ ∂Δ[m + 1].ι) :=
    (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 fun a b h =>
      Prod.ext (congrArg Prod.fst h :) (Subtype.ext (congrArg Prod.snd h :))
  have : Mono (inclMap P ▷ (Δ[m + 1] : SSet.{max u v})) :=
    (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 fun a b h =>
      Prod.ext ((mono_iff_injective ((inclMap P).app d)).1 inferInstance (congrArg Prod.fst h :))
        (congrArg Prod.snd h :)
  obtain ⟨G, hG₁, hG₂⟩ := exists_map_on_union (nerve (WithInitial P) ◁ ∂Δ[m + 1].ι)
    (inclMap P ▷ Δ[m + 1]) u u' (by
      rintro d ⟨a, t⟩ ⟨a', t'⟩ h
      obtain rfl : a = (inclMap P).app d a' := (congrArg Prod.fst h :)
      obtain rfl : t.1 = t' := (congrArg Prod.snd h :)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hku d)
        ((a', t) : (nerve P ⊗ (∂Δ[m + 1] : SSet.{max u v})).obj d))
  let e : (base P (m + 1) : SSet.{max u v}) ⟶ _ :=
    Subcomplex.lift ((base P (m + 1)).ι ≫ (cylinderIso P (m + 1)).inv) (by
      rintro d _ ⟨x, rfl⟩
      exact baseProd_le_union P (m + 1) d (by
        exact (congrArg (fun z => z ∈ (base P (m + 1)).obj d) (ConcreteCategory.congr_hom
          (NatTrans.congr_app (cylinderIso P (m + 1)).inv_hom_id d) x.1)).mpr x.2))
  let v₀ := (cylinderIso P (m + 1)).inv ≫ nerve (WithInitial P) ◁ c ≫ g
  have huq : G ≫ q = Subcomplex.ι _ ≫ nerve (WithInitial P) ◁ c ≫ g := by
    ext d ⟨z, hz⟩
    rcases hz with ⟨⟨a, t⟩, rfl⟩ | ⟨⟨a, t⟩, rfl⟩
    · refine (congrArg (q.app d) (hG₁ d (a, t) _)).trans ?_
      have h := uncurry_coCartesianFamilies_comp k
      rw [hk] at h
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h d)
        ((a, t) : (nerve (WithInitial P) ⊗ (∂Δ[m + 1] : SSet.{max u v})).obj d)
    · exact (congrArg (q.app d) (hG₂ d (a, t) _)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hu' d)
          ((a, t) : (nerve P ⊗ (Δ[m + 1] : SSet.{max u v})).obj d))
  have hw : (e ≫ G) ≫ q = (base P (m + 1)).ι ≫ v₀ := by
    rw [Category.assoc, huq]; rfl
  let y₁ : (∂Δ[m + 1] : SSet.{max u v}) _⦋0⦌ := boundaryVertex m (Fin.last (m + 1))
  have hlast : lastSliceBase P m ≫ e ≫ G = (homVertexEquiv _ X).symm (k.app _ y₁).1.1 := by
    rw [show (k.app _ y₁).1.1 = (k ≫ (coCartesianSections q g).ι ≫ fst _ _).app _ y₁ from rfl,
      homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    ext d a
    have hz : e.app d ((lastSliceBase P m).app d a) =
        ⟨(nerve (WithInitial P) ◁ ∂Δ[m + 1].ι).app d (a, (SSet.const y₁ : nerve (WithInitial P) ⟶
          (∂Δ[m + 1] : SSet.{max u v})).app d a), Or.inl ⟨_, rfl⟩⟩ := by
      refine Subtype.ext (Prod.ext rfl ?_)
      apply stdSimplex.objEquiv.injective
      ext i
      rfl
    exact (congrArg (G.app d) hz).trans (hG₁ d _ _)
  obtain ⟨F, hF, hFq⟩ := exists_extension (e ≫ G) v₀ hw (hlast ▸ hlim (k.app _ y₁))
  let l := (cylinderIso P (m + 1)).hom ≫ F
  have hl : ∀ d (z : (nerve (WithInitial P) ⊗ Δ[m + 1] : SSet.{max u v}).obj d)
      (hz : z ∈ (Subcomplex.range (nerve (WithInitial P) ◁ ∂Δ[m + 1].ι) ⊔
        Subcomplex.range (inclMap P ▷ Δ[m + 1])).obj d)
      (hb : (cylinderIso P (m + 1)).hom.app d z ∈ (base P (m + 1)).obj d),
      l.app d z = G.app d ⟨z, hz⟩ := fun d z hz hb => by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hF d) ⟨_, hb⟩).trans ?_
    exact congrArg (G.app d) (Subtype.ext (show
        ((cylinderIso P (m + 1)).hom ≫ (cylinderIso P (m + 1)).inv).app d z = z from
      ConcreteCategory.congr_hom (NatTrans.congr_app (cylinderIso P (m + 1)).hom_inv_id d) z))
  have hl₁ : nerve (WithInitial P) ◁ ∂Δ[m + 1].ι ≫ l = u := by
    ext d ⟨a, t⟩
    refine (hl d _ (Or.inl ⟨(a, t), rfl⟩) (Or.inr ?_)).trans (hG₁ d (a, t) _)
    obtain ⟨l, hl⟩ := not_forall.1 t.2
    exact ⟨l, fun i hi => hl ⟨i, hi⟩⟩
  obtain ⟨h, h₁, h₂⟩ := exists_hom_coCartesianFamilies l c
    (by rw [Category.assoc, hFq, Iso.hom_inv_id_assoc])
    fun a y => by
      have := isCoCartesianEdge_uncurry_coCartesianFamilies k a ⟨y, vertex_mem_boundary m y⟩
      rw [show MonoidalClosed.uncurry (k ≫ (coCartesianSections q g).ι ≫ fst _ _) =
        nerve (WithInitial P) ◁ ∂Δ[m + 1].ι ≫ l from hl₁.symm] at this
      exact this
  refine ⟨h, coCartesianFamilies_hom_ext ?_ ?_, ?_, h₂⟩
  · rw [Category.assoc, MonoidalClosed.uncurry_natural_left ∂Δ[m + 1].ι, h₁, hl₁]
  · rw [Category.assoc, h₂, hk]
  · rw [h₁]
    ext d ⟨a, t⟩
    refine (hl d _ (Or.inr ⟨(a, t), rfl⟩) (Or.inl fun i h => ?_)).trans (hG₂ d (a, t) _)
    cases h

/-- If coCartesian sections over `P◁` are limit cones and those over `P` extend, restriction
between them is a trivial fibration. -/
theorem exists_restriction_trivialFibration [InnerFibration q]
    (hlim : ∀ k : (coCartesianSections q g : SSet.{max u v}) _⦋0⦌,
      IsLimitCone q ((homVertexEquiv _ X).symm k.1.1))
    (hext : ∀ k : (coCartesianSections q (inclMap P ▷ Z ≫ g) : SSet.{max u v}) _⦋0⦌,
      ∃ k' : (coCartesianSections q g : SSet.{max u v}) _⦋0⦌,
        inclMap P ≫ (homVertexEquiv _ X).symm k'.1.1 = (homVertexEquiv _ X).symm k.1.1 ∧
          k'.1.2 = k.1.2) :
    ∃ r : (coCartesianSections q g : SSet.{max u v}) ⟶
        (coCartesianSections q (inclMap P ▷ Z ≫ g) : SSet.{max u v}),
      MonoidalClosed.uncurry (r ≫ (coCartesianSections q (inclMap P ▷ Z ≫ g)).ι ≫ fst _ _) =
          inclMap P ▷ (coCartesianSections q g : SSet.{max u v}) ≫
            MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _) ∧
        r ≫ (coCartesianSections q (inclMap P ▷ Z ≫ g)).ι ≫ snd _ _ =
          (coCartesianSections q g).ι ≫ snd _ _ ∧
        (monomorphisms SSet.{max u v}).rlp r := by
  obtain ⟨r, hr, hr'⟩ := exists_restriction q g
  refine ⟨r, hr, hr', ?_⟩
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  constructor
  intro k b w
  have hk : k ≫ (coCartesianSections q g).ι ≫ snd _ _ =
      ∂Δ[n].ι ≫ b ≫ (coCartesianSections q (inclMap P ▷ Z ≫ g)).ι ≫ snd _ _ := by
    rw [← hr', reassoc_of% w.w]
  obtain _ | m := n
  · obtain ⟨k', hk₁, hk₂⟩ := hext (yonedaEquiv b)
    refine ⟨⟨yonedaEquiv.symm k', ?_, yonedaEquiv.injective ?_⟩⟩
    · ext d ⟨t, ht⟩
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      refine Subtype.ext (Prod.ext ?_ ?_)
      · refine (homVertexEquiv (nerve P) _).symm.injective ?_
        rw [← hk₁, show (r.app _ k').1.1 =
          (r ≫ (coCartesianSections q (inclMap P ▷ Z ≫ g)).ι ≫ fst _ _).app _ k' from rfl,
          homVertexEquiv_symm_app_eq_lift_comp_uncurry, hr,
          show k'.1.1 = ((coCartesianSections q g).ι ≫ fst _ _).app _ k' from rfl,
          homVertexEquiv_symm_app_eq_lift_comp_uncurry]
        ext d a
        rfl
      · refine Eq.trans ?_ hk₂
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hr' (op ⦋0⦌)) k'
  · let u' := MonoidalClosed.uncurry (b ≫ (coCartesianSections q (inclMap P ▷ Z ≫ g)).ι ≫ fst _ _)
    obtain ⟨h, h₁, h₂, h₃⟩ := exists_family_filler (m := m) hlim k u' _
      (uncurry_coCartesianFamilies_comp b) hk (by
        rw [MonoidalClosed.uncurry_natural_left k, ← whisker_exchange_assoc, ← hr,
          ← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left,
          reassoc_of% w.w])
    refine ⟨⟨h, h₁, coCartesianFamilies_hom_ext ?_ ?_⟩⟩
    · refine Eq.trans ?_ h₂
      rw [Category.assoc, MonoidalClosed.uncurry_natural_left h, hr,
        MonoidalClosed.uncurry_natural_left h]
      exact whisker_exchange_assoc _ _ _
    · rw [Category.assoc, hr', h₃]

end InfinityCat.ConeCylinder
