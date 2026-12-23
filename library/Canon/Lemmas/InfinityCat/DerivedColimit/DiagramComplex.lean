import Canon.CategoryTheory.Enriched.ChainComplexDG
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Transport
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# The complex of a diagram of complexes

A diagram of chain complexes in the differential graded nerve has a complex with, in degree `s`,
the sum over the nondegenerate `a`-simplices of the shape of the terms of degree `s - a` of their
first vertices.  Its differential is the one for which the inclusions of the summands form a
cocone, and this cocone is universal for all complexes.

## Main definitions and results

* `InfinityCat.DiagramComplex.complexOf`: complexes with these sums as terms.
* `InfinityCat.DiagramComplex.leg`, `InfinityCat.DiagramComplex.descHom`: the summands and the
  morphisms out of the sums.
* `InfinityCat.DiagramComplex.twistEq_coneValue_leg`: the equation that determines the differential.
* `InfinityCat.DiagramComplex.diagramComplex`: the complex of the diagram.
* `InfinityCat.DiagramComplex.exists_isUniversal`: the universal cocone.
-/

universe v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet
open CochainComplex.HomComplex

noncomputable section

namespace InfinityCat.DiagramComplex

open EnrichedDGCategory DGNerve

section

variable {A : Type u} [Category.{v} A] [Preadditive A] {L M N : ChainComplex A ℤ}

/-- A morphism of the differential graded category of complexes as a cochain. -/
def toCochain {r : ℤ} (z : (hom (k := ℤ) M N).X r) :
    Cochain (reindexUp A M) (reindexUp A N) (-r) :=
  z

/-- Morphisms are equal when their components are. -/
theorem hom_ext {r : ℤ} {z z' : (hom (k := ℤ) M N).X r}
    (h : ∀ p t hp, (toCochain z).v p t hp = (toCochain z').v p t hp) : z = z' :=
  Cochain.ext _ _ h

/-- The components of zero. -/
theorem toCochain_zero_v {r : ℤ} (p t : ℤ) (h : p + -r = t) :
    (toCochain (0 : (hom (k := ℤ) M N).X r)).v p t h = 0 :=
  rfl

/-- The components of a composite. -/
theorem toCochain_comp_v {p q n : ℤ} (h : p + q = n) (u : (hom (k := ℤ) M N).X p)
    (l : (hom (k := ℤ) L M).X q) (x y z : ℤ) (hy : x + -q = y) (hz : y + -p = z) :
    (toCochain (comp (k := ℤ) p q n h u l)).v x z (by omega) =
      (toCochain l).v x y hy ≫ (toCochain u).v y z hz :=
  Cochain.comp_v (toCochain l) (toCochain u) (by omega) x y z hy hz

/-- The components of a differential. -/
theorem toCochain_d_v {p p' : ℤ} (h : -1 + p = p') (z : (hom (k := ℤ) M N).X p) (x y : ℤ)
    (hy : x + -p' = y) :
    (toCochain (((hom (k := ℤ) M N).d p p').hom z)).v x y hy =
      (toCochain z).v x (y - 1) (by omega) ≫ (reindexUp A N).d (y - 1) y +
        (-p').negOnePow •
          ((reindexUp A M).d x (x + 1) ≫ (toCochain z).v (x + 1) y (by omega)) :=
  δ_v (-p) (-p') (by omega) (toCochain z) x y hy (y - 1) (x + 1) rfl rfl

/-- A component read at an equal degree. -/
theorem eqToHom_comp_v {r : ℤ} (z : (hom (k := ℤ) M N).X r) {p p' t : ℤ}
    (hp : p = p') (h : p + -r = t) (h' : p' + -r = t) :
    eqToHom (congrArg (reindexUp A M).X hp) ≫ (toCochain z).v p' t h' =
      (toCochain z).v p t h := by
  subst hp; exact Category.id_comp _

end

variable {A : Type u} [Category.{v} A] [Abelian A] {K : SSet.{max u v}}
  (q : K ⟶ dgNerve ℤ (ChainComplex A ℤ))

/-- The complex at the first vertex of a nondegenerate simplex. -/
abbrev vertexComplex (i : Σ a : ℕ, K.nonDegenerate a) : ChainComplex A ℤ :=
  (q.app (op ⦋i.1⦌) i.2.1).obj 0

variable [HasCoproductsOfShape (Σ a : ℕ, K.nonDegenerate a) A]

/-- The sum in degree `s` of the shifted first vertices. -/
def term (s : ℤ) : A :=
  ∐ fun i : Σ a : ℕ, K.nonDegenerate a => (vertexComplex q i).X (s - i.1)

variable (d : ∀ s s' : ℤ, term q s ⟶ term q s')
  (h₁ : ∀ s s', ¬ (ComplexShape.down ℤ).Rel s s' → d s s' = 0)
  (h₂ : ∀ s s' s'', (ComplexShape.down ℤ).Rel s s' → (ComplexShape.down ℤ).Rel s' s'' →
    d s s' ≫ d s' s'' = 0)

/-- The complex on the sums with a given differential. -/
def complexOf : ChainComplex A ℤ where
  X := term q
  d := d
  shape := h₁
  d_comp_d' := h₂

/-- The inclusion of the summand of a nondegenerate simplex, of the degree of its dimension. -/
def inclusion (i : Σ a : ℕ, K.nonDegenerate a) :
    (hom (k := ℤ) (vertexComplex q i) (complexOf q d h₁ h₂)).X (i.1 : ℤ) :=
  Cochain.mk (F := reindexUp A (vertexComplex q i)) (G := reindexUp A (complexOf q d h₁ h₂))
    (n := -(i.1 : ℤ)) fun p t h =>
      eqToHom (congrArg (vertexComplex q i).X (show -p = -t - i.1 by omega)) ≫
        Sigma.ι (fun i => (vertexComplex q i).X (-t - i.1)) i

open Classical in
/-- The leg at a simplex of the shape: its inclusion if it is nondegenerate, and zero otherwise. -/
def leg (a : ℕ) (κ : K _⦋a⦌) :
    (hom (k := ℤ) ((q.app (op ⦋a⦌) κ).obj 0) (complexOf q d h₁ h₂)).X (a : ℤ) :=
  if h : κ ∈ K.nonDegenerate a then inclusion q d h₁ h₂ ⟨a, κ, h⟩ else 0

/-- The legs of degenerate simplices vanish. -/
theorem leg_eq_zero (a : ℕ) (κ : K _⦋a⦌) (h : κ ∈ K.degenerate a) :
    leg q d h₁ h₂ a κ = 0 :=
  dif_neg fun h' => (mem_nonDegenerate_iff_notMem_degenerate K κ).1 h' h

/-- The legs of nondegenerate simplices are the inclusions. -/
theorem leg_eq_inclusion (i : Σ a : ℕ, K.nonDegenerate a) :
    leg q d h₁ h₂ i.1 i.2.1 = inclusion q d h₁ h₂ i :=
  dif_pos i.2.2

variable {V : ChainComplex A ℤ} {r : ℤ}

/-- The morphism out of the sums with given restrictions to the summands. -/
def descHom (φ : ∀ i, (hom (k := ℤ) (vertexComplex q i) V).X (r + (i.1 : ℕ))) :
    (hom (k := ℤ) (complexOf q d h₁ h₂) V).X r :=
  Cochain.mk (F := reindexUp A (complexOf q d h₁ h₂)) (G := reindexUp A V) (n := -r) fun p t h =>
    Sigma.desc fun i =>
      eqToHom (congrArg (vertexComplex q i).X (show -p - i.1 = -(p + i.1) by omega)) ≫
        (φ i : Cochain (reindexUp A (vertexComplex q i)) (reindexUp A V) (-(r + (i.1 : ℕ)))).v
          (p + i.1) t (by omega)

/-- The components of an inclusion. -/
theorem toCochain_inclusion_v (i : Σ a : ℕ, K.nonDegenerate a) (p t : ℤ)
    (h : p + -(i.1 : ℤ) = t) :
    (toCochain (inclusion q d h₁ h₂ i)).v p t h =
      eqToHom (congrArg (vertexComplex q i).X (show -p = -t - i.1 by omega)) ≫
        Sigma.ι (fun i => (vertexComplex q i).X (-t - i.1)) i :=
  rfl

/-- The components of a morphism out of the sums. -/
theorem toCochain_descHom_v
    (φ : ∀ i, (hom (k := ℤ) (vertexComplex q i) V).X (r + (i.1 : ℕ))) (p t : ℤ) (h : p + -r = t) :
    (toCochain (descHom q d h₁ h₂ φ)).v p t h = Sigma.desc fun i =>
      eqToHom (congrArg (vertexComplex q i).X (show -p - i.1 = -(p + i.1) by omega)) ≫
        (toCochain (φ i)).v (p + i.1) t (by omega) :=
  rfl

/-- A morphism out of the sums restricts to the given ones. -/
theorem comp_descHom_inclusion
    (φ : ∀ i, (hom (k := ℤ) (vertexComplex q i) V).X (r + (i.1 : ℕ)))
    (i : Σ a : ℕ, K.nonDegenerate a) :
    comp (k := ℤ) r i.1 (r + (i.1 : ℕ)) rfl (descHom q d h₁ h₂ φ) (inclusion q d h₁ h₂ i) = φ i := by
  refine hom_ext fun p t h => ?_
  rw [toCochain_comp_v _ _ _ p (p - i.1) t (by omega) (by omega), toCochain_inclusion_v,
    toCochain_descHom_v]
  refine (Category.assoc _ _ _).trans
    ((congrArg _ (Sigma.ι_desc _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (eqToHom_trans _ _)).trans ?_
  exact eqToHom_comp_v (φ i) (by omega) _ _

/-- A morphism out of the sums is zero when its restrictions are. -/
theorem eq_zero_of_comp_inclusion (ψ : (hom (k := ℤ) (complexOf q d h₁ h₂) V).X r)
    (h : ∀ i : Σ a : ℕ, K.nonDegenerate a,
      comp (k := ℤ) r i.1 (r + (i.1 : ℕ)) rfl ψ (inclusion q d h₁ h₂ i) = 0) : ψ = 0 := by
  refine hom_ext fun p t hp => ?_
  refine Sigma.hom_ext _ _ fun i => ?_
  have h' := congrArg (fun z => (toCochain z).v (p + i.1) t (by omega)) (h i)
  simp only [toCochain_comp_v (u := ψ) rfl (inclusion q d h₁ h₂ i) (p + i.1) p t (by omega) hp,
    toCochain_inclusion_v, toCochain_zero_v] at h'
  refine (cancel_epi (eqToHom (congrArg (vertexComplex q i).X
    (show -(p + i.1) = -p - (i.1 : ℤ) by omega)))).1 ?_
  exact (Category.assoc _ _ _).symm.trans (h'.trans
    ((congrArg _ comp_zero).trans comp_zero).symm)

omit d h₁ h₂

/-- The sums with zero differential. -/
abbrev graded : ChainComplex A ℤ :=
  complexOf q 0 (fun _ _ _ => rfl) fun _ _ _ _ _ => comp_zero

/-- The legs into the sums with zero differential. -/
abbrev gradedLeg (a : ℕ) (κ : K _⦋a⦌) :
    (hom (k := ℤ) ((q.app (op ⦋a⦌) κ).obj 0) (graded q)).X (a : ℤ) :=
  leg q 0 (fun _ _ _ => rfl) (fun _ _ _ _ _ => comp_zero) a κ

/-- What the twisted differential of a leg must add to its differential. -/
def twistTarget (a : ℕ) : ∀ κ : K _⦋a⦌,
    (hom (k := ℤ) ((q.app (op ⦋a⦌) κ).obj 0) (graded q)).X (-1 + (a : ℕ)) :=
  match a with
  | 0 => fun κ => -((hom (k := ℤ) ((q.app (op ⦋0⦌) κ).obj 0) (graded q)).d ((0 : ℕ) : ℤ)
      (-1 + ((0 : ℕ) : ℤ))).hom (gradedLeg q 0 κ)
  | a + 1 => fun κ =>
    castHom (topObj_castSucc (graded q) (q.app (op ⦋a + 1⦌) κ) 0)
        (topObj_last (graded q) (q.app (op ⦋a + 1⦌) κ))
        (show (a : ℤ) = -1 + ((a + 1 : ℕ) : ℤ) by omega)
        (rhs (coneValue q (gradedLeg q) κ) a 0 (Fin.last _) (midChain (a + 1))) -
      ((hom (k := ℤ) ((q.app (op ⦋a + 1⦌) κ).obj 0) (graded q)).d ((a + 1 : ℕ) : ℤ)
        (-1 + ((a + 1 : ℕ) : ℤ))).hom (gradedLeg q (a + 1) κ)

/-- The endomorphism of degree `-1` of the sums that gives the differential. -/
def twistHom : (hom (k := ℤ) (graded q) (graded q)).X (-1) :=
  descHom q 0 (fun _ _ _ => rfl) (fun _ _ _ _ _ => comp_zero) fun i => twistTarget q i.1 i.2.1

/-- The endomorphism is a cycle, both differentials being zero. -/
theorem d_twistHom :
    ((hom (k := ℤ) (graded q) (graded q)).d (-1) (-2)).hom (twistHom q) = 0 := by
  refine hom_ext fun p t h => ?_
  rw [toCochain_d_v (by norm_num) _ p t h, toCochain_zero_v]
  have e : ∀ i j, (reindexUp A (graded q)).d i j = 0 := fun _ _ => rfl
  simp [e]

/-- The legs satisfy the equations of the nerve for the twisted differential. -/
theorem twistEq_coneValue_leg (a : ℕ) (κ : K _⦋a⦌) :
    TwistEq (coneValue q (gradedLeg q) κ) (topEnd (twistHom q) (q.app (op ⦋a⦌) κ)) a 0
      (midChain a) := by
  have hU : topObj (graded q) (q.app (op ⦋a⦌) κ) (0 : Fin (a + 1 + 1)) = _ :=
    topObj_castSucc (graded q) (q.app (op ⦋a⦌) κ) 0
  have hV : topObj (graded q) (q.app (op ⦋a⦌) κ) (Fin.last (a + 1)) = graded q :=
    topObj_last (graded q) (q.app (op ⦋a⦌) κ)
  have hleg : castHom hU hV rfl (coneValue q (gradedLeg q) κ a 0 (Fin.last _) (midChain a)) =
      gradedLeg q a κ :=
    eq_of_heq ((castHom_heq _ _ _ _).trans (coneValue_midChain κ))
  have hinj : ∀ {p : ℤ} {x y : (hom (k := ℤ) (topObj (graded q) (q.app (op ⦋a⦌) κ) 0)
      (topObj (graded q) (q.app (op ⦋a⦌) κ) (Fin.last _))).X p},
      castHom hU hV rfl x = castHom hU hV rfl y → x = y := fun {p x y} h =>
    eq_of_heq ((castHom_heq _ _ _ x).symm.trans ((heq_of_eq h).trans (castHom_heq _ _ _ y)))
  have key : κ ∈ K.nonDegenerate a →
      comp (k := ℤ) (-1) a (-1 + (a : ℕ)) rfl (twistHom q) (gradedLeg q a κ) = twistTarget q a κ :=
    fun h => by
      rw [gradedLeg, leg_eq_inclusion q 0 _ _ ⟨a, κ, h⟩]
      exact comp_descHom_inclusion q 0 _ _ _ ⟨a, κ, h⟩
  have htw : ∀ (p : ℤ) (h : -1 + (a : ℤ) = p),
      castHom hU hV rfl (twist (topEnd (twistHom q) (q.app (op ⦋a⦌) κ)) (a : ℤ) p h
        (coneValue q (gradedLeg q) κ a 0 (Fin.last _) (midChain a))) =
        castHom rfl rfl h
          (((hom (k := ℤ) ((q.app (op ⦋a⦌) κ).obj 0) (graded q)).d (a : ℤ) (-1 + (a : ℤ))).hom
              (gradedLeg q a κ) +
            comp (k := ℤ) (-1) a (-1 + (a : ℕ)) rfl (twistHom q) (gradedLeg q a κ)) := by
    rintro p rfl
    refine (castHom_twist hU hV (D' := twistHom q) (cast_heq _ _) _ _ _ _).trans ?_
    rw [hleg]
    rfl
  cases a with
  | zero =>
    refine hinj ((htw _ _).trans ?_)
    rw [key (by simp [SSet.nondegenerate_zero]), twistTarget, add_neg_cancel, map_zero, map_zero]
  | succ a =>
    refine hinj ((htw _ _).trans ?_)
    by_cases h : κ ∈ K.nonDegenerate (a + 1)
    · rw [key h, twistTarget, add_sub_cancel]
      exact eq_of_heq ((castHom_heq _ _ _ _).trans ((castHom_heq _ _ _ _).trans
        (castHom_heq _ _ _ _).symm))
    · have h' : κ ∈ K.degenerate (a + 1) := by
        rw [mem_degenerate_iff_notMem_nonDegenerate]
        exact h
      rw [rhs_coneValue_eq_zero (leg_eq_zero q 0 _ _) κ h', gradedLeg, leg_eq_zero q 0 _ _ _ κ h']
      simp

/-- Twisting twice annihilates the sums. -/
theorem twistHom_comp_twistHom :
    comp (k := ℤ) (-1) (-1) (-2) (by norm_num) (twistHom q) (twistHom q) = 0 :=
  eq_zero_of_comp_inclusion q 0 (fun _ _ _ => rfl) (fun _ _ _ _ _ => comp_zero) _ fun i => by
    rw [← leg_eq_inclusion q 0 _ _ i]
    exact comp_comp_leg_eq_zero (d_twistHom q) (twistEq_coneValue_leg q) _ _ _ _

/-- The differential of the complex of the diagram. -/
def differential (s s' : ℤ) : term q s ⟶ term q s' :=
  if h : s' + 1 = s then eqToHom (congrArg (term q) (neg_neg s).symm) ≫
    (toCochain (twistHom q)).v (-s) (-s') (by omega) ≫ eqToHom (congrArg (term q) (neg_neg s'))
  else 0

/-- The differential vanishes outside its degree. -/
theorem differential_shape (s s' : ℤ) (h : ¬ (ComplexShape.down ℤ).Rel s s') :
    differential q s s' = 0 :=
  dif_neg h

/-- The differential squares to zero. -/
theorem differential_comp (s s' s'' : ℤ) (h : (ComplexShape.down ℤ).Rel s s')
    (h' : (ComplexShape.down ℤ).Rel s' s'') :
    differential q s s' ≫ differential q s' s'' = 0 := by
  have hs : s' + 1 = s := h
  have hs' : s'' + 1 = s' := h'
  rw [differential, dif_pos hs, differential, dif_pos hs']
  have key : ∀ {X Y Z Z' V W : A} (a : X ⟶ Y) (f : Y ⟶ Z) (b : Z ⟶ Z') (c : Z' ⟶ Z) (g : Z ⟶ V)
      (e : V ⟶ W), b ≫ c = 𝟙 Z → f ≫ g = 0 → (a ≫ f ≫ b) ≫ c ≫ g ≫ e = 0 := by
    intro X Y Z Z' V W a f b c g e hbc hfg
    simp only [Category.assoc, reassoc_of% hbc, reassoc_of% hfg, zero_comp, comp_zero]
  refine key _ _ _ _ _ _ ?_ ?_
  · exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  · refine (toCochain_comp_v (show (-1 : ℤ) + -1 = -2 by norm_num) (twistHom q) (twistHom q) _ _ _
      _ _).symm.trans ?_
    rw [twistHom_comp_twistHom]
    rfl

/-- The complex of a diagram. -/
abbrev diagramComplex : ChainComplex A ℤ :=
  complexOf q (differential q) (differential_shape q) (differential_comp q)

/-- The differential in the reindexed complex is the twist. -/
theorem reindexUp_d (p t : ℤ) (h : p + -(-1) = t) :
    (reindexUp A (diagramComplex q)).d p t = (toCochain (twistHom q)).v p t h := by
  show differential q (-p) (-t) = _
  rw [differential, dif_pos (by omega)]
  have key : ∀ (p' t' : ℤ) (hp : p' = p) (ht : t' = t) (h' : p' + -(-1) = t'),
      eqToHom (congrArg (fun x => term q (-x)) hp.symm) ≫
        (toCochain (twistHom q)).v p' t' h' ≫ eqToHom (congrArg (fun x => term q (-x)) ht) =
      (toCochain (twistHom q)).v p t h := by
    rintro _ _ rfl rfl h'
    exact (Category.id_comp _).trans (Category.comp_id _)
  exact key _ _ (neg_neg p) (neg_neg t) _

/-- A morphism into the sums, read as one into the complex of the diagram. -/
def retarget {U : ChainComplex A ℤ} {n : ℤ} (z : (hom (k := ℤ) U (graded q)).X n) :
    (hom (k := ℤ) U (diagramComplex q)).X n :=
  Cochain.mk (F := reindexUp A U) (G := reindexUp A (diagramComplex q)) (n := -n) fun p t h =>
    (toCochain z).v p t h

/-- Morphisms into the sums, read as morphisms into the complex of the diagram. -/
def untwisting : Untwisting (twistHom q) (diagramComplex q) where
  toHom U n :=
    { toFun := retarget q
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  toHom_comp {U W} p p' n h u l := hom_ext fun x z hz => by
    refine (toCochain_comp_v h u l x (x + -p') z rfl (by omega)).trans ?_
    exact (toCochain_comp_v h (retarget q u) l x (x + -p') z rfl (by omega)).symm
  d_toHom {U} p p' h z := hom_ext fun x t ht => by
    refine (toCochain_d_v h (retarget q z) x t ht).trans ?_
    show _ = (toCochain (((hom (k := ℤ) U (graded q)).d p p').hom z)).v x t ht +
      (toCochain (comp (k := ℤ) (-1) p p' h (twistHom q) z)).v x t ht
    rw [toCochain_d_v h z x t ht, toCochain_comp_v h (twistHom q) z x (t - 1) t (by omega)
      (by omega), reindexUp_d q (t - 1) t (by omega),
      show (reindexUp A (graded q)).d (t - 1) t = 0 from rfl]
    rw [comp_zero, zero_add]
    exact add_comm _ _

/-- The inclusions are the images of those with zero differential. -/
theorem untwisting_gradedLeg (a : ℕ) (κ : K _⦋a⦌) :
    (untwisting q).toHom _ _ (gradedLeg q a κ) =
      leg q (differential q) (differential_shape q) (differential_comp q) a κ := by
  by_cases h : κ ∈ K.nonDegenerate a
  · rw [gradedLeg, leg_eq_inclusion q 0 _ _ ⟨a, κ, h⟩,
      leg_eq_inclusion q (differential q) _ _ ⟨a, κ, h⟩]
    rfl
  · have h' : κ ∈ K.degenerate a := by
      rw [mem_degenerate_iff_notMem_nonDegenerate]
      exact h
    rw [gradedLeg, leg_eq_zero q 0 _ _ a κ h', leg_eq_zero q (differential q) _ _ a κ h', map_zero]

/-- The inclusions of the summands form a cocone, universal for all complexes. -/
theorem exists_isUniversal : ∃ c : TopCocone q (diagramComplex q), c.IsUniversal Set.univ ∧
    ∀ (a : ℕ) (κ : K _⦋a⦌),
      HEq (c.leg κ) (leg q (differential q) (differential_shape q) (differential_comp q) a κ) := by
  obtain ⟨c, hc⟩ := (untwisting q).exists_topCocone (fun a κ h => leg_eq_zero q 0 _ _ a κ h)
    (twistEq_coneValue_leg q)
  have hleg : ∀ (a : ℕ) (κ : K _⦋a⦌),
      HEq (c.leg κ) (leg q (differential q) (differential_shape q) (differential_comp q) a κ) :=
    fun a κ => (hc a κ).trans (heq_of_eq (untwisting_gradedLeg q a κ))
  have hobj : ∀ (a : ℕ) (κ : K _⦋a⦌), (c.simplex κ).obj 0 = (q.app (op ⦋a⦌) κ).obj 0 := fun a κ =>
    congrFun (congrArg Simplex.obj (c.map_castSucc κ)) 0
  refine ⟨c, ⟨fun {V} _ r ψ h => ?_, fun {V} _ r φ hφ => ?_⟩, hleg⟩
  · refine eq_zero_of_comp_inclusion q _ _ _ ψ fun i => ?_
    refine eq_of_heq ((comp_heq (hobj i.1 i.2.1).symm rfl rfl rfl rfl _ _ HEq.rfl ?_).trans
      ((heq_of_eq (h i.1 i.2.1 _ rfl)).trans (zero_heq (hobj i.1 i.2.1) rfl rfl)))
    exact (heq_of_eq (leg_eq_inclusion q _ _ _ i).symm).trans (hleg i.1 i.2.1).symm
  · refine ⟨descHom q _ _ _ (r := (r : ℤ)) fun i => castHom (hobj i.1 i.2.1) rfl rfl (φ i.1 i.2.1),
      fun a κ => ?_⟩
    by_cases h : κ ∈ K.nonDegenerate a
    · refine eq_of_heq ((comp_heq (hobj a κ) rfl rfl rfl rfl _ _ HEq.rfl
        ((hleg a κ).trans (heq_of_eq (leg_eq_inclusion q _ _ _ ⟨a, κ, h⟩)))).trans
          ((heq_of_eq (comp_descHom_inclusion q _ _ _ _ ⟨a, κ, h⟩)).trans (castHom_heq _ _ _ _)))
    · have h' : κ ∈ K.degenerate a := by
        rw [mem_degenerate_iff_notMem_nonDegenerate]
        exact h
      have h0 : c.leg κ = 0 := eq_of_heq ((hleg a κ).trans
        ((heq_of_eq (leg_eq_zero q _ _ _ a κ h')).trans (zero_heq (hobj a κ).symm rfl rfl)))
      rw [h0, map_zero, hφ a κ h']

end InfinityCat.DiagramComplex
