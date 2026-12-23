import Canon.AlgebraicTopology.StableHomotopy.HomotopyOrbits
import Canon.AlgebraicTopology.StableHomotopy.Smash
import Canon.Lemmas.MilnorJoin.Principal

/-!
# Two properties of the homotopy orbit spectrum

* `FoundationalLemmas.HomotopyOrbits.existsUnique_desc`: a map out of `X_{hG}` into a spectrum `A`
  is the same as a family of continuous maps `EG × X_n → A_n` that are invariant under the
  diagonal action, collapse `EG × {base}` and commute with the structure maps; in other words,
  as a map out of `EG₊ ∧ X` that is equivariant for the trivial action on `A`.
* `FoundationalLemmas.HomotopyOrbits.trivialIso`: for a spectrum `A` with the trivial action,
  `A_{hG}` is the smash product `A ∧ BG₊`.
-/

universe u

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace FoundationalLemmas.HomotopyOrbits

open GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G]

section Desc

variable (X : GSpectrum.{u} G) {A : SequentialSpectrum.{u}}

/-- The class `[e, x]` of a pair in the homotopy orbit space `EG₊ ∧_G X_n`. -/
abbrev cls (n : ℕ) (e : MilnorJoin G) (x : X.space n) : X.homotopyOrbits.space n :=
  Quot.mk _ (e, x)

/-- The smash product is taken over `G`: `[g • e, g • x] = [e, x]`. -/
theorem cls_smul (n : ℕ) (g : G) (e : MilnorJoin G) (x : X.space n) :
    cls X n (g • e) (X.act n g x) = cls X n e x :=
  (Quot.sound (Or.inl ⟨g, rfl, rfl⟩) : cls X n e x = cls X n (g • e) (X.act n g x)).symm

/-- The pairs over the base point are collapsed: `[e, base] = base`. -/
theorem cls_base (n : ℕ) (e : MilnorJoin G) :
    cls X n e (X.base n) = X.homotopyOrbits.base n :=
  Quot.sound (Or.inr ⟨rfl, rfl⟩)

/-- The classes `[e, x]` depend continuously on the pair. -/
theorem continuous_cls (n : ℕ) :
    Continuous fun p : MilnorJoin G × X.space n => cls X n p.1 p.2 :=
  continuous_quot_mk

/-- **The universal property of the homotopy orbits**: continuous maps `EG × X_n → A_n` that are
constant on the orbits of the diagonal action, send `EG × {base}` to the base point and commute
with the structure maps come from exactly one map of spectra `X_{hG} ⟶ A`. -/
theorem existsUnique_desc (f : ∀ n, C(MilnorJoin G × X.space n, A.space n))
    (hact : ∀ n (g : G) (e : MilnorJoin G) x, f n (g • e, X.act n g x) = f n (e, x))
    (hbase : ∀ n (e : MilnorJoin G), f n (e, X.base n) = A.base n)
    (hstruct : ∀ n t (e : MilnorJoin G) x,
      f (n + 1) (e, X.structMap n (t, x)) = A.structMap n (t, f n (e, x))) :
    ∃! φ : X.homotopyOrbits ⟶ A,
      ∀ n e x, SequentialSpectrum.Hom.app φ n (cls X n e x) = f n (e, x) := by
  refine ⟨{
    app := fun n => ⟨Quot.lift (f n) fun p q h => ?_, continuous_quot_lift _ (f n).continuous⟩
    app_base := fun n => hbase n _
    app_structMap := fun n t => Quot.ind fun q => hstruct n t q.1 q.2 }, fun _ _ _ => rfl,
    fun φ hφ => SequentialSpectrum.hom_ext fun n => Quot.ind fun q => hφ n q.1 q.2⟩
  obtain ⟨e, x⟩ := p
  obtain ⟨e', x'⟩ := q
  rcases h with ⟨g, he, hx⟩ | ⟨hp, hq⟩
  · exact (hact n g e x).symm.trans (congrArg (f n) (Prod.ext he hx))
  · rw [show x = X.base n from hp, show x' = X.base n from hq, hbase, hbase]

/-- A map out of `X_{hG}` gives a continuous, invariant, base point preserving family of maps on
`EG × X_n` that commutes with the structure maps. -/
theorem desc_conditions (φ : X.homotopyOrbits ⟶ A) (n : ℕ) :
    (Continuous fun p : MilnorJoin G × X.space n =>
        SequentialSpectrum.Hom.app φ n (cls X n p.1 p.2)) ∧
      (∀ (g : G) e x, SequentialSpectrum.Hom.app φ n (cls X n (g • e) (X.act n g x)) =
        SequentialSpectrum.Hom.app φ n (cls X n e x)) ∧
      (∀ e, SequentialSpectrum.Hom.app φ n (cls X n e (X.base n)) = A.base n) ∧
      ∀ t e x, SequentialSpectrum.Hom.app φ (n + 1) (cls X (n + 1) e (X.structMap n (t, x))) =
        A.structMap n (t, SequentialSpectrum.Hom.app φ n (cls X n e x)) :=
  ⟨(SequentialSpectrum.Hom.app φ n).continuous.comp (continuous_cls X n),
    fun g e x => congrArg _ (cls_smul X n g e x),
    fun e => (congrArg _ (cls_base X n e)).trans (φ.app_base n),
    fun t e x => φ.app_structMap n t (cls X n e x)⟩

end Desc

section Trivial

variable [IsTopologicalGroup G] (A : SequentialSpectrum.{u})

/-- The space `BG₊`: the orbit space of `EG` with a disjoint base point. -/
abbrev BasePlus (G : Type u) [Group G] [TopologicalSpace G] : Type u :=
  MilnorJoin.Base G ⊕ PUnit.{u + 1}

/-- The spectrum `A ∧ BG₊`. -/
abbrev smashBasePlus (G : Type u) [Group G] [TopologicalSpace G] (A : SequentialSpectrum.{u}) :
    SequentialSpectrum.{u} :=
  A.smash (BasePlus G) (Sum.inr PUnit.unit)

/-- The map `A_{hG} → A ∧ BG₊`, `[e, x] ↦ [x, e mod G]`. -/
def trivialHom : ((trivial G).obj A).homotopyOrbits ⟶ smashBasePlus G A where
  app n := ⟨Quot.lift
      (fun p : MilnorJoin G × A.space n =>
        A.smashMk (BasePlus G) (Sum.inr PUnit.unit) n (p.2, Sum.inl (MilnorJoin.proj G p.1)))
      (by
        rintro ⟨e, x⟩ ⟨e', x'⟩ (⟨g, he, hx⟩ | ⟨hp, hq⟩)
        · have he' : g • e = e' := he
          have hx' : x = x' := hx
          subst hx'
          exact congrArg (fun b => A.smashMk (BasePlus G) (Sum.inr PUnit.unit) n (x, Sum.inl b))
            (MilnorJoin.proj_eq_proj_iff.2 ⟨g, he'⟩).symm
        · exact Quot.sound ⟨Or.inl hp, Or.inl hq⟩),
    continuous_quot_lift _ ((A.smashMk (BasePlus G) (Sum.inr PUnit.unit) n).continuous.comp
      (continuous_snd.prodMk
        (continuous_inl.comp (MilnorJoin.continuous_proj.comp continuous_fst))))⟩
  app_base _ := Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩
  app_structMap _ _ := Quot.ind fun _ => rfl

/-- The underlying map of the inverse on `A_n × BG₊`. -/
def trivialInvFun (n : ℕ) (p : A.space n × BasePlus G) :
    ((trivial G).obj A).homotopyOrbits.space n :=
  p.2.elim
    (Quotient.lift (fun e : MilnorJoin.Point G => cls ((trivial G).obj A) n e p.1)
      fun e e' h => (Quot.sound (Or.inl (by
        obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 h
        exact ⟨g, hg, rfl⟩)) :
          cls ((trivial G).obj A) n e' p.1 = cls ((trivial G).obj A) n e p.1).symm)
    fun _ => ((trivial G).obj A).homotopyOrbits.base n

/-- The inverse on `A_n × BG₊` is continuous. -/
theorem continuous_trivialInvFun (n : ℕ) :
    Continuous (trivialInvFun (G := G) A n) := by
  have hq : Topology.IsQuotientMap
      (Prod.map id (Sum.map (MilnorJoin.proj G) id) :
        A.space n × (MilnorJoin.Point G ⊕ PUnit.{u + 1}) → A.space n × BasePlus G) :=
    (IsOpenMap.id.prodMap (MilnorJoin.isOpenMap_proj.sumMap IsOpenMap.id)).isQuotientMap
      (continuous_id.prodMap (MilnorJoin.continuous_proj.sumMap continuous_id))
      (Function.surjective_id.prodMap (MilnorJoin.surjective_proj.sumMap Function.surjective_id))
  rw [hq.continuous_iff]
  have e : trivialInvFun (G := G) A n ∘ Prod.map id (Sum.map (MilnorJoin.proj G) id) =
      (Sum.elim (fun p : A.space n × MilnorJoin.Point G => cls ((trivial G).obj A) n p.2 p.1)
        fun _ => ((trivial G).obj A).homotopyOrbits.base n) ∘ Homeomorph.prodSumDistrib := by
    funext ⟨x, z⟩
    rcases z with e | e <;> rfl
  rw [e]
  exact (((continuous_cls ((trivial G).obj A) n).comp
    (continuous_snd.prodMk continuous_fst)).sumElim continuous_const).comp
      Homeomorph.prodSumDistrib.continuous

/-- The map `A ∧ BG₊ → A_{hG}`, `[x, e mod G] ↦ [e, x]`. -/
def trivialInv : smashBasePlus G A ⟶ ((trivial G).obj A).homotopyOrbits where
  app n := ⟨Quot.lift (trivialInvFun A n) (by
      have key : ∀ p : A.space n × BasePlus G,
          A.IsCollapsed (BasePlus G) {Sum.inr PUnit.unit} n p →
            trivialInvFun A n p = ((trivial G).obj A).homotopyOrbits.base n := by
        rintro ⟨x, b | b⟩ hp
        · obtain ⟨e, rfl⟩ := MilnorJoin.surjective_proj b
          rcases hp with hp | hp
          · exact Quot.sound (Or.inr ⟨hp, rfl⟩)
          · exact absurd hp (by simp)
        · rfl
      exact fun p q h => (key p h.1).trans (key q h.2).symm),
    continuous_quot_lift _ (continuous_trivialInvFun A n)⟩
  app_base _ := rfl
  app_structMap n t := Quot.ind fun q => by
    obtain ⟨x, b | b⟩ := q
    · obtain ⟨e, rfl⟩ := MilnorJoin.surjective_proj b
      rfl
    · exact (((trivial G).obj A).homotopyOrbits.structMap_base n t).symm

/-- **For the trivial action `A_{hG}` is `A ∧ BG₊`**, by `[e, x] ↦ [x, e mod G]`. -/
def trivialIso : ((trivial G).obj A).homotopyOrbits ≅ smashBasePlus G A where
  hom := trivialHom A
  inv := trivialInv A
  hom_inv_id := SequentialSpectrum.hom_ext fun _ => Quot.ind fun _ => rfl
  inv_hom_id := SequentialSpectrum.hom_ext fun n => Quot.ind fun q => by
    obtain ⟨x, b | b⟩ := q
    · obtain ⟨e, rfl⟩ := MilnorJoin.surjective_proj b
      rfl
    · exact Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩

/-- The isomorphism on classes. -/
theorem trivialIso_hom_cls (n : ℕ) (e : MilnorJoin G) (x : A.space n) :
    SequentialSpectrum.Hom.app (trivialIso (G := G) A).hom n (cls ((trivial G).obj A) n e x) =
      A.smashMk (BasePlus G) (Sum.inr PUnit.unit) n (x, Sum.inl (MilnorJoin.proj G e)) :=
  rfl

end Trivial

end FoundationalLemmas.HomotopyOrbits
