import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.Lemmas.InfinityCat.NerveElements
import Mathlib.Data.ZMod.Basic

/-!
# Surjections with a shared label

In the operad of the group with two elements an arrow over a pointed map `⟨m⟩ → ⟨n⟩` has one
label for each point of `⟨n⟩`. Keep only the surjective pointed maps, each with one label shared
by all points of the target, and no label when the target is `⟨0⟩`. Every edge is then
coCartesian, every family of colours is a family of projections, and the lifting problems of a
relative product can be solved if the fillers of the horns need not fit together. They need
not fit together: a family of two distinct labels comes from no arrow into `⟨2⟩`.

## Main definitions and results

* `FoundationalLemmas.InfinityOperad.sharedLabelProj`: the map to `N(Fin_*)`.
* `FoundationalLemmas.InfinityOperad.exists_fillers_sharedLabel`: the separate fillers.
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace FoundationalLemmas.InfinityOperad

/-- A pointed map hits every point of the target other than the base point. -/
def Hits (f : Arrow FinPtd.{0}) : Prop :=
  ∀ j : Fin f.right.card, ∃ i, f.hom i = some j

/-- The objects: the pointed finite sets. -/
@[ext]
structure SharedLabel where
  /-- The underlying pointed finite set. -/
  pt : FinPtd.{0}

namespace SharedLabel

/-- A surjective pointed map with a label, which is trivial if the target is `⟨0⟩`. -/
@[ext]
structure Hom (a b : SharedLabel) where
  /-- The pointed map. -/
  map : a.pt ⟶ b.pt
  /-- It is surjective. -/
  hits : Hits (Arrow.mk map)
  /-- The label. -/
  label : ZMod 2
  /-- There is no label over `⟨0⟩`. -/
  label_eq_zero : b.pt.card = 0 → label = 0

/-- The source of a surjection onto a non-empty set is non-empty. -/
theorem card_ne_zero {a b : FinPtd.{0}} {f : a ⟶ b} (hf : Hits (Arrow.mk f)) (hb : b.card ≠ 0) :
    a.card ≠ 0 := fun ha => by
  obtain ⟨i, -⟩ := hf (⟨0, Nat.pos_of_ne_zero hb⟩ : Fin b.card)
  exact absurd (show i.val < 0 from ha ▸ i.isLt) (Nat.not_lt_zero _)

instance : Category SharedLabel where
  Hom := Hom
  id a := ⟨𝟙 a.pt, fun j => ⟨j, rfl⟩, 0, fun _ => rfl⟩
  comp {a b c} f g := ⟨f.map ≫ g.map, fun k => by
      obtain ⟨j, hj⟩ := g.hits k
      obtain ⟨i, hi⟩ := f.hits j
      exact ⟨i, (congrArg (fun z => Option.bind z g.map) hi).trans hj⟩,
    if c.pt.card = 0 then 0 else f.label + g.label, fun h => if_pos h⟩
  id_comp {a b} f := Hom.ext (Category.id_comp _) (by
    dsimp only
    split_ifs with h
    exacts [(f.label_eq_zero h).symm, zero_add _])
  comp_id {a b} f := Hom.ext (Category.comp_id _) (by
    dsimp only
    split_ifs with h
    exacts [(f.label_eq_zero h).symm, add_zero _])
  assoc {a b c d} f g h := Hom.ext (Category.assoc _ _ _) (by
    dsimp only
    split_ifs with hd hc
    · rfl
    · exact absurd hc (card_ne_zero h.hits hd)
    · exact add_assoc _ _ _)

/-- The forgetful functor to pointed finite sets. -/
def forget : SharedLabel ⥤ FinPtd.{0} where
  obj a := a.pt
  map f := f.map

/-- The label of a composite. -/
theorem comp_label {a b c : SharedLabel} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).label = if c.pt.card = 0 then 0 else f.label + g.label :=
  rfl

/-- Identifications do not change labels. -/
theorem conj_label {a a' b b' : SharedLabel} (h : a = a') (h' : b' = b) (f : a' ⟶ b') :
    (eqToHom h ≫ f ≫ eqToHom h').label = f.label := by
  subst h h'
  simp

/-- Identifications lie over identifications. -/
theorem conj_map {a a' b b' : SharedLabel} (h : a = a') (h' : b' = b) (f : a' ⟶ b') :
    (eqToHom h ≫ f ≫ eqToHom h').map =
      eqToHom (congrArg pt h) ≫ f.map ≫ eqToHom (congrArg pt h') := by
  subst h h'
  simp

/-- Chains with the same pointed maps and the same labels are equal. -/
theorem chain_ext {m : ℕ} {s t : ComposableArrows SharedLabel m}
    (h : s ⋙ forget = t ⋙ forget)
    (hl : ∀ (a b : Fin (m + 1)) (hab : a ≤ b),
      (s.map (homOfLE hab)).label = (t.map (homOfLE hab)).label) : s = t := by
  refine CategoryTheory.Functor.ext (fun a => SharedLabel.ext (Functor.congr_obj h a))
    fun a b φ => Hom.ext ?_ ((hl a b (leOfHom φ)).trans (conj_label _ _ _).symm)
  have := Functor.congr_hom h φ
  rw [conj_map]
  exact this

/-- The chain over a chain of surjections with given labels. -/
def chain {m : ℕ} (T : ComposableArrows FinPtd.{0} m)
    (hT : ∀ (a b : Fin (m + 1)) (hab : a ≤ b), Hits (Arrow.mk (T.map (homOfLE hab))))
    (l : ∀ a b : Fin (m + 1), a ≤ b → ZMod 2)
    (h₀ : ∀ a b hab, (T.obj b).card = 0 → l a b hab = 0) (hid : ∀ a, l a a le_rfl = 0)
    (hcomp : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c), (T.obj c).card ≠ 0 →
      l a c (hab.trans hbc) = l a b hab + l b c hbc) : ComposableArrows SharedLabel m where
  obj a := ⟨T.obj a⟩
  map {a b} φ := ⟨T.map φ, hT a b (leOfHom φ), l a b (leOfHom φ), h₀ a b (leOfHom φ)⟩
  map_id a := Hom.ext (T.map_id a) (hid a)
  map_comp {a b c} φ ψ := Hom.ext (T.map_comp φ ψ) (by
    rw [comp_label]
    split_ifs with h
    exacts [h₀ _ _ _ h, hcomp _ _ _ (leOfHom φ) (leOfHom ψ) h])

end SharedLabel

/-- The nerve of the surjections with a shared label. -/
abbrev sharedLabel : SSet.{0} := nerve SharedLabel

/-- The map to `N(Fin_*)`. -/
def sharedLabelProj : sharedLabel ⟶ NFin.{0} := nerveMap SharedLabel.forget

section Edges

variable {m : ℕ} {A : (Δ[m] : SSet.{0}).Subcomplex} (σ : (A : SSet.{0}) ⟶ sharedLabel)

/-- The label of the image of an edge. -/
def edgeLabel (e : (A : SSet.{0}) _⦋1⦌) : ZMod 2 :=
  ((σ.app _ e : ComposableArrows SharedLabel 1).map' 0 1).label

/-- The edge between two vertices of a simplex. -/
abbrev simplexEdge (a b : Fin (m + 1)) (hab : a ≤ b) : (Δ[m] : SSet.{0}) _⦋1⦌ :=
  stdSimplex.objMk (SimplexCategory.mkOfLe a b hab).toOrderHom

/-- Every edge joins two vertices. -/
theorem exists_eq_simplexEdge (e : (A : SSet.{0}) _⦋1⦌) :
    ∃ a b hab, ∃ h : simplexEdge a b hab ∈ A.obj (op ⦋1⦌),
      e = (⟨_, h⟩ : (A : SSet.{0}) _⦋1⦌) := by
  have he : e.1 = simplexEdge (e.1 0) (e.1 1)
      ((stdSimplex.asOrderHom e.1).monotone (Fin.zero_le 1)) :=
    stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  exact ⟨_, _, _, he ▸ e.2, Subtype.ext he⟩

/-- The label over an edge of a simplex is that of the arrow between its two vertices. -/
theorem edgeLabel_map {d : ℕ} (s : (A : SSet.{0}) _⦋d⦌) (a b : Fin (d + 1)) (hab : a ≤ b) :
    edgeLabel σ ((A : SSet.{0}).map (SimplexCategory.mkOfLe a b hab).op s) =
      ((σ.app _ s : ComposableArrows SharedLabel d).map (homOfLE hab)).label :=
  by
  rw [edgeLabel, NatTrans.naturality_apply]
  rfl

variable {σ} in
/-- Maps to the nerve are determined by their composites to `N(Fin_*)` and their labels. -/
theorem hom_ext_of_edgeLabel {σ' : (A : SSet.{0}) ⟶ sharedLabel}
    (h : σ ≫ sharedLabelProj = σ' ≫ sharedLabelProj)
    (hl : ∀ e, edgeLabel σ e = edgeLabel σ' e) : σ = σ' := by
  ext d s
  obtain ⟨⟨d⟩⟩ := d
  refine SharedLabel.chain_ext (congrArg (fun φ => φ.app _ s) h) fun a b hab => ?_
  have := hl ((A : SSet.{0}).map (SimplexCategory.mkOfLe a b hab).op s)
  rw [edgeLabel_map, edgeLabel_map] at this
  exact this

/-- Along a triangle the labels add up, unless the last vertex lies over `⟨0⟩`. -/
theorem edgeLabel_triangle {a b c : Fin (m + 1)} (hab : a ≤ b) (hbc : b ≤ c)
    (hT : stdSimplex.objMk (SimplexCategory.mkOfLeComp a b c hab hbc).toOrderHom ∈ A.obj (op ⦋2⦌))
    (h₁ : simplexEdge a c (hab.trans hbc) ∈ A.obj (op ⦋1⦌))
    (h₂ : simplexEdge a b hab ∈ A.obj (op ⦋1⦌)) (h₀ : simplexEdge b c hbc ∈ A.obj (op ⦋1⦌))
    (hc : ((σ.app _ ⟨_, h₁⟩ : ComposableArrows SharedLabel 1).obj 1).pt.card ≠ 0) :
    edgeLabel σ ⟨_, h₁⟩ = edgeLabel σ ⟨_, h₂⟩ + edgeLabel σ ⟨_, h₀⟩ := by
  let t : (A : SSet.{0}) _⦋2⦌ := ⟨_, hT⟩
  let f : ∀ i j : Fin 3, i ≤ j → (A : SSet.{0}) _⦋1⦌ := fun i j h =>
    (A : SSet.{0}).map (SimplexCategory.mkOfLe i j h).op t
  have e₁ : (⟨_, h₁⟩ : (A : SSet.{0}) _⦋1⦌) = f 0 2 (by decide) :=
    Subtype.ext (stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  have e₂ : (⟨_, h₂⟩ : (A : SSet.{0}) _⦋1⦌) = f 0 1 (by decide) :=
    Subtype.ext (stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  have e₀ : (⟨_, h₀⟩ : (A : SSet.{0}) _⦋1⦌) = f 1 2 (by decide) :=
    Subtype.ext (stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  rw [e₁] at hc
  rw [e₁, e₂, e₀]
  simp only [f, edgeLabel_map]
  replace hc : ((σ.app _ t : ComposableArrows SharedLabel 2).obj 2).pt.card ≠ 0 := fun h =>
    hc ((congrArg (fun z : ComposableArrows SharedLabel 1 => (z.obj 1).pt.card)
      (NatTrans.naturality_apply σ
        (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide)).op t)).trans h)
  exact (congrArg SharedLabel.Hom.label ((σ.app _ t : ComposableArrows SharedLabel 2).map_comp
    (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) (homOfLE (show (1 : Fin 3) ≤ 2 by decide)))).trans
    (if_neg hc)

variable {T : ComposableArrows FinPtd.{0} m}
  (hσ : A.ι ≫ SSet.yonedaEquiv.symm (T : NFin.{0} _⦋m⦌) = σ ≫ sharedLabelProj)

include hσ

/-- The pointed map under an edge. -/
theorem arrow_eq {a b : Fin (m + 1)} (hab : a ≤ b) (h : simplexEdge a b hab ∈ A.obj (op ⦋1⦌)) :
    Arrow.mk (T.map (homOfLE hab)) =
      Arrow.mk (((σ.app _ ⟨_, h⟩ : ComposableArrows SharedLabel 1).map' 0 1).map) :=
  congrArg (fun z : ComposableArrows FinPtd.{0} 1 => Arrow.mk (z.map' 0 1))
    (congrArg (fun φ => φ.app _ ⟨_, h⟩) hσ)

/-- The pointed maps under edges are surjective. -/
theorem hits_of_mem {a b : Fin (m + 1)} (hab : a ≤ b) (h : simplexEdge a b hab ∈ A.obj (op ⦋1⦌)) :
    Hits (Arrow.mk (T.map (homOfLE hab))) :=
  (arrow_eq σ hσ hab h).symm ▸ ((σ.app _ ⟨_, h⟩ : ComposableArrows SharedLabel 1).map' 0 1).hits

/-- A chain of surjections with labels that agree on the edges of `A` is an extension. -/
theorem exists_extension
    (hT : ∀ (a b : Fin (m + 1)) (hab : a ≤ b), Hits (Arrow.mk (T.map (homOfLE hab))))
    (l : ∀ a b : Fin (m + 1), a ≤ b → ZMod 2)
    (h₀ : ∀ a b hab, (T.obj b).card = 0 → l a b hab = 0) (hid : ∀ a, l a a le_rfl = 0)
    (hcomp : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c), (T.obj c).card ≠ 0 →
      l a c (hab.trans hbc) = l a b hab + l b c hbc)
    (hl : ∀ a b hab h, l a b hab = edgeLabel σ ⟨simplexEdge a b hab, h⟩) :
    ∃ σ' : Δ[m] ⟶ sharedLabel, A.ι ≫ σ' = σ ∧
      σ' ≫ sharedLabelProj = SSet.yonedaEquiv.symm (T : NFin.{0} _⦋m⦌) := by
  have hp : SSet.yonedaEquiv.symm
        (SharedLabel.chain T hT l h₀ hid hcomp : sharedLabel _⦋m⦌) ≫ sharedLabelProj =
      SSet.yonedaEquiv.symm (T : NFin.{0} _⦋m⦌) := (yonedaEquiv_symm_comp _ _).trans rfl
  refine ⟨_, hom_ext_of_edgeLabel ?_ fun e => ?_, hp⟩
  · rw [Category.assoc, hp, hσ]
  · obtain ⟨a, b, hab, h, rfl⟩ := exists_eq_simplexEdge e
    exact hl a b hab h

end Edges

variable {k : ℕ}

/-- An edge or triangle of the horn at the last vertex misses some other vertex. -/
theorem mem_horn_of_forall_ne {d : ℕ} (f : Fin (d + 1) →o Fin (k + 3)) (j : Fin (k + 3))
    (hj : j ≠ Fin.last (k + 2)) (h : ∀ l, f l ≠ j) :
    stdSimplex.objMk f ∈ (Λ[k + 2, Fin.last (k + 2)] : (Δ[k + 2] : SSet.{0}).Subcomplex).obj
      (op ⦋d⦌) :=
  (mem_horn_iff_notMem_range _ _).2 ⟨j, hj, fun ⟨l, hl⟩ => h l hl⟩

/-- An edge or triangle of the boundary misses some vertex. -/
theorem mem_boundary_of_forall_ne {d : ℕ} (f : Fin (d + 1) →o Fin (k + 2)) (j : Fin (k + 2))
    (h : ∀ l, f l ≠ j) :
    stdSimplex.objMk f ∈ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{0}).Subcomplex).obj (op ⦋d⦌) :=
  (mem_boundary_iff_notMem_range _).2 ⟨j, fun ⟨l, hl⟩ => h l hl⟩

/-- The edges to the last vertex lie in the horn. -/
theorem mem_horn_to_last (a : Fin (k + 3)) :
    simplexEdge a (Fin.last (k + 2)) (Fin.le_last a) ∈
      (Λ[k + 2, Fin.last (k + 2)] : (Δ[k + 2] : SSet.{0}).Subcomplex).obj (op ⦋1⦌) :=
  mem_horn_of_forall_ne _ (if a = 0 then 1 else 0)
    (by split_ifs <;> simp [Fin.ext_iff]) fun l => by
      fin_cases l
      · change a ≠ _
        split_ifs with h
        exacts [h ▸ by simp, h]
      · change Fin.last _ ≠ _
        split_ifs <;> simp [Fin.ext_iff]

/-- A horn at the last vertex, whose last vertex lies over a non-empty set, extends over every
simplex of surjections: the labels of the edges to the last vertex give all others. -/
theorem exists_hornFiller (σ : (Λ[k + 2, Fin.last (k + 2)] : SSet.{0}) ⟶ sharedLabel)
    {T : ComposableArrows FinPtd.{0} (k + 2)}
    (hσ : Λ[k + 2, Fin.last (k + 2)].ι ≫ SSet.yonedaEquiv.symm (T : NFin.{0} _⦋k + 2⦌) =
      σ ≫ sharedLabelProj)
    (hlast : (T.obj (Fin.last (k + 2))).card ≠ 0)
    (hT : ∀ (a b : Fin (k + 2)) (hab : a.castSucc ≤ b.castSucc),
      Hits (Arrow.mk (T.map (homOfLE hab)))) :
    ∃ σ', Λ[k + 2, Fin.last (k + 2)].ι ≫ σ' = σ ∧
      σ' ≫ sharedLabelProj = SSet.yonedaEquiv.symm (T : NFin.{0} _⦋k + 2⦌) := by
  have hall : ∀ (a b : Fin (k + 3)) (hab : a ≤ b), Hits (Arrow.mk (T.map (homOfLE hab))) := by
    intro a b hab
    by_cases hb : b = Fin.last (k + 2)
    · subst hb
      exact hits_of_mem σ hσ _ (mem_horn_to_last a)
    · obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.2 hb
      obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2
        ((lt_of_le_of_lt hab (Fin.castSucc_lt_last b')).ne)
      exact hT a' b' hab
  let L : Fin (k + 3) → ZMod 2 := fun a => edgeLabel σ ⟨_, mem_horn_to_last a⟩
  refine exists_extension σ hσ hall (fun a b _ => L a - L b)
    (fun a b _ hb => absurd hb
      (SharedLabel.card_ne_zero (hall b (Fin.last _) (Fin.le_last b)) hlast))
    (fun a => sub_self _) (fun a b c _ _ _ => (sub_add_sub_cancel _ _ _).symm) fun a b hab h => ?_
  obtain ⟨j, hj, hj'⟩ := (mem_horn_iff_notMem_range _ _).1 h
  have htri := mem_horn_of_forall_ne
    (SimplexCategory.mkOfLeComp a b (Fin.last (k + 2)) hab (Fin.le_last b)).toOrderHom j hj
    fun l => by
      fin_cases l
      exacts [fun e => hj' ⟨0, e⟩, fun e => hj' ⟨1, e⟩, Ne.symm hj]
  have := edgeLabel_triangle σ hab (Fin.le_last b) htri (mem_horn_to_last a) h
    (mem_horn_to_last b) (fun e => hlast ((congrArg (fun f : Arrow FinPtd.{0} => f.right.card)
      (arrow_eq σ hσ (Fin.le_last a) (mem_horn_to_last a))).trans e))
  exact sub_eq_iff_eq_add.2 this

/-- A boundary whose last vertex lies over `⟨0⟩` extends over every simplex of surjections. -/
theorem exists_boundaryFiller (ω : (∂Δ[k + 1] : SSet.{0}) ⟶ sharedLabel)
    {T : ComposableArrows FinPtd.{0} (k + 1)}
    (hω : ∂Δ[k + 1].ι ≫ SSet.yonedaEquiv.symm (T : NFin.{0} _⦋k + 1⦌) = ω ≫ sharedLabelProj)
    (hlast : (T.obj (Fin.last (k + 1))).card = 0)
    (hT : ∀ (a b : Fin (k + 2)) (hab : a ≤ b), Hits (Arrow.mk (T.map (homOfLE hab)))) :
    ∃ ω', ∂Δ[k + 1].ι ≫ ω' = ω ∧
      ω' ≫ sharedLabelProj = SSet.yonedaEquiv.symm (T : NFin.{0} _⦋k + 1⦌) := by
  classical
  let l : ∀ a b : Fin (k + 2), a ≤ b → ZMod 2 := fun a b hab =>
    if h : simplexEdge a b hab ∈ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{0}).Subcomplex).obj (op ⦋1⦌)
    then edgeLabel ω ⟨_, h⟩ else 0
  have h₀ : ∀ a b hab, (T.obj b).card = 0 → l a b hab = 0 := fun a b hab hb => by
    simp only [l]
    split_ifs with h
    · exact SharedLabel.Hom.label_eq_zero _
        ((congrArg (fun f : Arrow FinPtd.{0} => f.right.card) (arrow_eq ω hω hab h)).symm.trans hb)
    · rfl
  have hcomp : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c), (T.obj c).card ≠ 0 →
      l a c (hab.trans hbc) = l a b hab + l b c hbc := fun a b c hab hbc hc => by
    have hc' : c < Fin.last (k + 1) := Fin.lt_last_iff_ne_last.2 fun e => hc (e ▸ hlast)
    have h₁ := mem_boundary_of_forall_ne (SimplexCategory.mkOfLe a c (hab.trans hbc)).toOrderHom
      (Fin.last (k + 1)) fun i => by
        fin_cases i
        exacts [((hab.trans hbc).trans_lt hc').ne, hc'.ne]
    have h₂ := mem_boundary_of_forall_ne (SimplexCategory.mkOfLe a b hab).toOrderHom
      (Fin.last (k + 1)) fun i => by
        fin_cases i
        exacts [((hab.trans hbc).trans_lt hc').ne, (hbc.trans_lt hc').ne]
    have h₃ := mem_boundary_of_forall_ne (SimplexCategory.mkOfLe b c hbc).toOrderHom
      (Fin.last (k + 1)) fun i => by
        fin_cases i
        exacts [(hbc.trans_lt hc').ne, hc'.ne]
    have htri := mem_boundary_of_forall_ne
      (SimplexCategory.mkOfLeComp a b c hab hbc).toOrderHom (Fin.last (k + 1)) fun i => by
        fin_cases i
        exacts [((hab.trans hbc).trans_lt hc').ne, (hbc.trans_lt hc').ne, hc'.ne]
    simp only [l, dif_pos h₁, dif_pos h₂, dif_pos h₃]
    exact edgeLabel_triangle ω hab hbc htri h₁ h₂ h₃ fun e =>
      hc ((congrArg (fun f : Arrow FinPtd.{0} => f.right.card) (arrow_eq ω hω _ h₁)).trans e)
  refine exists_extension ω hω hT l h₀ (fun a => ?_) hcomp fun a b hab h => dif_pos h
  by_cases ha : (T.obj a).card = 0
  · exact h₀ a a le_rfl ha
  · exact add_eq_left.1 (hcomp a a a le_rfl le_rfl ha).symm

/-- A map into `⟨n⟩` is surjective if its composites with the maps `ρⁱ` are. -/
theorem hits_of_comp_rho (f : Arrow FinPtd.{0}) {n : ℕ} (hb : f.right = FinPtd.of n)
    (h : ∀ i : Fin n, ∃ (a b c : FinPtd.{0}) (u : a ⟶ b) (v : b ⟶ c), Arrow.mk u = f ∧
      Arrow.mk v = Arrow.mk (FinPtd.rho n i) ∧ Hits (Arrow.mk (u ≫ v))) : Hits f := by
  obtain ⟨a, b, f⟩ := f
  obtain rfl : b = FinPtd.of n := hb
  intro (j : Fin n)
  obtain ⟨a', b', c', u, v, hu, hv, huv⟩ := h j
  obtain rfl : a' = a := congrArg Comma.left hu
  obtain rfl : b' = FinPtd.of n := congrArg Comma.right hu
  obtain rfl : c' = FinPtd.of 1 := congrArg Comma.right hv
  obtain rfl : u = f := Arrow.mk_injective _ _ hu
  obtain rfl : v = FinPtd.rho n j := Arrow.mk_injective _ _ hv
  obtain ⟨i, hi⟩ := huv (0 : Fin 1)
  obtain ⟨l, hl, hl'⟩ := Option.bind_eq_some_iff.1
    (show (u i).bind (FinPtd.rho n j) = some (0 : Fin 1) from hi)
  refine ⟨i, hl.trans (congrArg some ?_)⟩
  by_contra hne
  simp [FinPtd.rho, hne] at hl'

/-- The lifting problems of a relative product are solved by simplices that need not fit
together. -/
theorem exists_fillers_sharedLabel {n : ℕ} (x : sharedLabel _⦋0⦌) (e : Fin n → sharedLabel _⦋1⦌)
    (hx : sharedLabelProj.app _ x = NFin.pt n)
    (he : ∀ i, sharedLabelProj.app _ (e i) = (NFin.rho n i).edge) (k : ℕ)
    (ω₀ : (∂Δ[k + 1] : SSet.{0}) ⟶ sharedLabel)
    (σ : Fin n → ((Λ[k + 2, Fin.last (k + 2)] : SSet.{0}) ⟶ sharedLabel))
    (τ₀ : Δ[k + 1] ⟶ NFin.{0})
    (τ : Fin n → (Δ[k + 2] ⟶ NFin.{0}))
    (h₁ : ∀ v : (∂Δ[k + 1] : SSet.{0}) _⦋0⦌,
      v.1 = stdSimplex.obj₀Equiv.symm (Fin.last (k + 1)) → ω₀.app _ v = x)
    (h₂ : ∀ i, (σ i).app _ (horn.edge (k + 2) (Fin.last (k + 2)) (Fin.last (k + 1)).castSucc
      (Fin.last (k + 2)) (Fin.le_last _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
        exact Finset.card_le_two.trans (by omega))) = e i)
    (h₃ : ∀ i m (s : (∂Δ[k + 1] : SSet.{0}).obj m)
      (t : (Λ[k + 2, Fin.last (k + 2)] : SSet.{0}).obj m),
      t.1 = (stdSimplex.δ (Fin.last (k + 2))).app m s.1 → (σ i).app m t = ω₀.app m s)
    (h₄ : ∂Δ[k + 1].ι ≫ τ₀ = ω₀ ≫ sharedLabelProj)
    (h₅ : ∀ i, Λ[k + 2, Fin.last (k + 2)].ι ≫ τ i = σ i ≫ sharedLabelProj)
    (h₆ : ∀ i, stdSimplex.δ (Fin.last (k + 2)) ≫ τ i = τ₀) :
    ∃ ω : Δ[k + 1] ⟶ sharedLabel, ∂Δ[k + 1].ι ≫ ω = ω₀ ∧ ω ≫ sharedLabelProj = τ₀ ∧
      ∀ i, ∃ σ' : Δ[k + 2] ⟶ sharedLabel,
        Λ[k + 2, Fin.last (k + 2)].ι ≫ σ' = σ i ∧ σ' ≫ sharedLabelProj = τ i := by
  obtain ⟨T₀, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ₀
  choose T hT using fun i => SSet.yonedaEquiv.symm.surjective (τ i)
  obtain rfl : τ = fun i => SSet.yonedaEquiv.symm (T i) := funext fun i => (hT i).symm
  have hL : T₀.obj (Fin.last (k + 1)) = FinPtd.of n := by
    have hmem : stdSimplex.obj₀Equiv.symm (Fin.last (k + 1)) ∈
        (∂Δ[k + 1] : (Δ[k + 1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 (k + 1) (by omega)]; trivial
    have := congrArg (fun φ => φ.app (op ⦋0⦌) ⟨_, hmem⟩) h₄
    exact congrArg (fun z : ComposableArrows FinPtd.{0} 0 => z.obj 0)
      (this.trans ((congrArg (sharedLabelProj.app _) (h₁ ⟨_, hmem⟩ rfl)).trans hx))
  have hsucc : ∀ i (a b : Fin (k + 2)) (hab : a ≤ b) (hab' : a.castSucc ≤ b.castSucc),
      Arrow.mk ((T i).map (homOfLE hab')) = Arrow.mk (T₀.map (homOfLE hab)) := fun i a b hab _ => by
    have := congrArg (fun φ => φ.app (op ⦋1⦌) (simplexEdge a b hab)) (h₆ i)
    have hd : (stdSimplex.δ (Fin.last (k + 2))).app (op ⦋1⦌) (simplexEdge a b hab) =
        simplexEdge a.castSucc b.castSucc
          (Fin.castSucc_le_castSucc_iff.2 hab) :=
      stdSimplex.ext _ _ fun l => by fin_cases l <;> exact Fin.succAbove_last_apply _
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, hd] at this
    exact congrArg (fun z : ComposableArrows FinPtd.{0} 1 => Arrow.mk (z.map' 0 1)) this
  have hrho : ∀ i, Arrow.mk ((T i).map (homOfLE (Fin.le_last (Fin.last (k + 1)).castSucc))) =
      Arrow.mk (FinPtd.rho.{0} n i) := fun i => by
    refine (arrow_eq (σ i) (h₅ i) _ (mem_horn_to_last _)).trans ?_
    refine congrArg (fun z : ComposableArrows FinPtd.{0} 1 => Arrow.mk (z.map' 0 1))
      (((congrArg (sharedLabelProj.app _) ?_)).trans (he i))
    refine Eq.trans (congrArg ((σ i).app _) (Subtype.ext ?_)) (h₂ i)
    exact stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  have hT₀ : ∀ (a b : Fin (k + 2)) (hab : a ≤ b), Hits (Arrow.mk (T₀.map (homOfLE hab))) := by
    intro a b hab
    by_cases hb : b = Fin.last (k + 1)
    · subst hb
      refine hits_of_comp_rho _ hL fun i => ⟨_, _, _, _, _,
        hsucc i a _ hab (Fin.castSucc_le_castSucc_iff.2 hab), hrho i, ?_⟩
      erw [← Functor.map_comp]
      exact hits_of_mem (σ i) (h₅ i) _ (mem_horn_to_last a.castSucc)
    · exact hits_of_mem ω₀ h₄ hab (mem_boundary_of_forall_ne _ (Fin.last (k + 1)) fun l => by
        fin_cases l
        exacts [(hab.trans_lt (Fin.lt_last_iff_ne_last.2 hb)).ne, hb])
  by_cases hn : n = 0
  · obtain ⟨ω, hω, hω'⟩ := exists_boundaryFiller ω₀ h₄ (hL ▸ hn) hT₀
    exact ⟨ω, hω, hω', fun i => absurd i.isLt (by omega)⟩
  have hfill : ∀ i, ∃ σ' : Δ[k + 2] ⟶ sharedLabel,
      Λ[k + 2, Fin.last (k + 2)].ι ≫ σ' = σ i ∧
        σ' ≫ sharedLabelProj = SSet.yonedaEquiv.symm (T i) := fun i =>
    exists_hornFiller (σ i) (h₅ i)
      (by rw [show (T i).obj (Fin.last (k + 2)) = FinPtd.of 1 from congrArg Arrow.right (hrho i)]
          exact Nat.one_ne_zero)
      fun a b hab => (hsucc i a b (Fin.castSucc_le_castSucc_iff.1 hab) hab).symm ▸ hT₀ a b _
  obtain ⟨σ', hσ', hσ''⟩ := hfill ⟨0, Nat.pos_of_ne_zero hn⟩
  refine ⟨stdSimplex.δ (Fin.last (k + 2)) ≫ σ', ?_, by rw [Category.assoc, hσ'', h₆], hfill⟩
  ext m s
  have hmem : (stdSimplex.δ (Fin.last (k + 2))).app m s.1 ∈
      (Λ[k + 2, Fin.last (k + 2)] : (Δ[k + 2] : SSet.{0}).Subcomplex).obj m := by
    obtain ⟨s, hs⟩ := s
    rw [mem_boundary_iff_notMem_range] at hs
    obtain ⟨j, hj⟩ := hs
    rw [mem_horn_iff_notMem_range]
    refine ⟨j.castSucc, (Fin.castSucc_lt_last j).ne, ?_⟩
    rintro ⟨a, ha⟩
    exact hj ⟨a, Fin.castSucc_injective _ (ha ▸ (Fin.succAbove_last_apply _).symm)⟩
  exact ((h₃ _ m s ⟨_, hmem⟩ rfl).symm.trans
    (congrArg (fun φ => φ.app m ⟨_, hmem⟩) hσ').symm).symm

/-- Every edge is coCartesian. -/
theorem isCoCartesianEdge_sharedLabel (e : sharedLabel _⦋1⦌) :
    IsCoCartesianEdge sharedLabelProj e := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (isCoCartesianEdge_nerveMap_mk₁_iff SharedLabel.forget f).2 fun c g w hw => ?_
  have hhits : Hits (Arrow.mk w) := fun j => by
    obtain ⟨i, hi⟩ := g.hits j
    obtain ⟨l, -, hl⟩ := Option.bind_eq_some_iff.1
      ((congrFun hw i).trans hi : (f.map i).bind w = some j)
    exact ⟨l, hl⟩
  refine ⟨⟨w, hhits, if c.pt.card = 0 then 0 else g.label - f.label, fun h => if_pos h⟩,
    ⟨rfl, SharedLabel.Hom.ext hw ?_⟩, ?_⟩
  · rw [SharedLabel.comp_label]
    split_ifs with h
    exacts [(g.label_eq_zero h).symm, add_sub_cancel _ _]
  · rintro k ⟨hk, rfl⟩
    refine SharedLabel.Hom.ext hk ?_
    rw [SharedLabel.comp_label]
    split_ifs with h
    exacts [k.label_eq_zero h, (add_sub_cancel_left _ _).symm]

/-- Inert maps have lifts. -/
theorem exists_inert_lift_sharedLabel (x : sharedLabel _⦋0⦌) (g : NFin.{0} _⦋1⦌)
    (hg : NFin.IsInertEdge g) (hx : NFin.δ 1 g = sharedLabelProj.app _ x) :
    ∃ e : sharedLabel _⦋1⦌, sharedLabel.δ 1 e = x ∧ sharedLabelProj.app _ e = g ∧
      IsCoCartesianEdge sharedLabelProj e := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective g
  obtain ⟨A, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain rfl : a = A.pt := congrArg (fun s : ComposableArrows FinPtd.{0} 0 => s.obj 0) hx
  exact ⟨ComposableArrows.mk₁ (X₁ := (⟨b⟩ : SharedLabel))
      (⟨f, fun j => (hg j).exists, 0, fun _ => rfl⟩ : A ⟶ ⟨b⟩), ComposableArrows.ext₀ rfl,
    (nerveMap_app_mk₁ SharedLabel.forget _).trans rfl, isCoCartesianEdge_sharedLabel _⟩

/-- The arrow over `ρⁱ` without a label. -/
def SharedLabel.rho (n : ℕ) (i : Fin n) :
    (⟨FinPtd.of n⟩ : SharedLabel) ⟶ ⟨FinPtd.of 1⟩ :=
  ⟨FinPtd.rho.{0} n i,
    fun (_ : Fin 1) => ⟨i, (if_pos rfl).trans (congrArg some (Subsingleton.elim _ _))⟩,
    0, fun _ => rfl⟩

/-- The edge over `ρⁱ` without a label. -/
def sharedRho (n : ℕ) (i : Fin n) : sharedLabel _⦋1⦌ :=
  ComposableArrows.mk₁ (SharedLabel.rho n i)

/-- Every family of colours is a family of projections. -/
theorem exists_projections_sharedLabel (n : ℕ) (c : Fin n → sharedLabel _⦋0⦌)
    (hc : ∀ i, sharedLabelProj.app _ (c i) = NFin.pt 1) :
    ∃ (x : sharedLabel _⦋0⦌) (e : Fin n → sharedLabel _⦋1⦌),
      sharedLabelProj.app _ x = NFin.pt n ∧ ∀ i, sharedLabel.δ 1 (e i) = x ∧
        sharedLabel.δ 0 (e i) = c i ∧ sharedLabelProj.app _ (e i) = (NFin.rho n i).edge ∧
        IsCoCartesianEdge sharedLabelProj (e i) :=
  ⟨ComposableArrows.mk₀ ⟨FinPtd.of n⟩, sharedRho n, ComposableArrows.ext₀ rfl, fun i =>
    ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ (SharedLabel.ext
      (congrArg (fun s : ComposableArrows FinPtd.{0} 0 => s.obj 0) (hc i)).symm),
      (nerveMap_app_mk₁ SharedLabel.forget _).trans rfl, isCoCartesianEdge_sharedLabel _⟩⟩

/-- The arrow over `ρⁱ` from `⟨2⟩` whose label is the index `i`. -/
def SharedLabel.indexed (i : Fin 2) : (⟨FinPtd.of 2⟩ : SharedLabel) ⟶ ⟨FinPtd.of 1⟩ :=
  ⟨FinPtd.rho.{0} 2 i, (SharedLabel.rho 2 i).hits, (i.val : ZMod 2),
    fun h => absurd h Nat.one_ne_zero⟩

/-- No arrow into `⟨2⟩` has the two distinct labels as its composites with the projections. -/
theorem not_exists_comp_rho_eq_indexed :
    ¬ ∃ h : (⟨FinPtd.of 2⟩ : SharedLabel) ⟶ ⟨FinPtd.of 2⟩,
      ∀ i, h ≫ SharedLabel.rho 2 i = SharedLabel.indexed i := by
  rintro ⟨h, hh⟩
  have h₀ : h.label + 0 = (0 : ZMod 2) := congrArg SharedLabel.Hom.label (hh 0)
  have h₁ : h.label + 0 = (1 : ZMod 2) := congrArg SharedLabel.Hom.label (hh 1)
  exact absurd (h₀.symm.trans h₁) (by decide)

end FoundationalLemmas.InfinityOperad
