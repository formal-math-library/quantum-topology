/-
Lines in the centre of the category of lines indexed by the integers.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.IntegerLines
import Canon.Lemmas.FurtherNotions.PointedTrace
import Canon.Lemmas.QuantumGroup.UnrolledSigma
import Canon.Lemmas.RelativeModular.Pointed

/-!
# Lines in the centre

A pair `(n, x)` of an integer and a unit gives an object of the centre of the category of lines
indexed by the integers, the line of degree `n` with the half-braidings of the character
`i ↦ x ^ i`.

## Main results

* `FurtherNotions.nonempty_centralLine_iso_unit_iff`, `FurtherNotions.nonempty_centralLine_iso_tensor_iff`:
  the unit object and tensor products.
* `FurtherNotions.scalar_dim_centralLine`, `FurtherNotions.braiding_braiding_centralLine_iff`,
  `FurtherNotions.scalar_twist_centralLine`: the dimensions, double braidings and twists.
* `FurtherNotions.nonempty_monoidal_centralLine`: lines whose pairs depend multiplicatively on the
  elements of an abelian group are the values of a monoidal functor.
* `FurtherNotions.exists_range_eq`: these lines are the powers of one of them, if only the unit object
  has the degree `0`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open FurtherTheory.IntegerLines

namespace FurtherNotions

/-- The line of degree `n` with the half-braidings of the character `i ↦ x ^ i`, for a pair
`(n, x)`. -/
def centralLine (p : ℤ × ℚˣ) : Center Line :=
  Pointed.centerObj p.1 (fun i => p.2 ^ i) (zpow_add p.2)

/-- The class of the lines in the centre with pairs `(n, x)` in a set. -/
def centralLines (S : Set (ℤ × ℚˣ)) : ObjectProperty (Center Line) :=
  .ofObj fun p : S => centralLine p

/-- The class contains the lines of its pairs. -/
theorem centralLines_centralLine {S : Set (ℤ × ℚˣ)} {p : ℤ × ℚˣ} (h : p ∈ S) :
    centralLines S (centralLine p) :=
  ObjectProperty.ofObj_apply (fun p : S => centralLine p) ⟨p, h⟩

/-- The lines of different pairs are different objects of the centre. -/
theorem centralLine_injective : Function.Injective centralLine := fun p q h =>
  Prod.ext (congrArg (fun E : Center Line => E.1.deg) h) (Units.ext (by
    simpa [centralLine] using
      congrArg (fun E : Center Line => Pointed.scalar (E.2.β (line 1)).hom) h))

/-- Objects of the centre whose degrees and half-braidings agree are isomorphic by a morphism of the
scalar `1`. -/
theorem exists_center_iso {E F : Center Line} (h : E.1.deg = F.1.deg)
    (hU : ∀ U, Pointed.scalar (E.2.β U).hom = Pointed.scalar (F.2.β U).hom) :
    ∃ e : E ≅ F, Pointed.scalar e.hom.f = 1 := by
  let f : E ⟶ F := ⟨(Pointed.isoOfUnit 1 h).hom, fun U => Pointed.hom_ext (by simp [hU])⟩
  have : IsIso f.f := (Pointed.isoOfUnit 1 h).isIso_hom
  exact ⟨Center.isoMk f, by simp [f]⟩

/-- Objects of the centre are isomorphic when their degrees and half-braidings agree. -/
theorem nonempty_center_iso_iff {E F : Center Line} :
    Nonempty (E ≅ F) ↔ E.1.deg = F.1.deg ∧
      ∀ U, Pointed.scalar (E.2.β U).hom = Pointed.scalar (F.2.β U).hom := by
  refine ⟨?_, fun ⟨h, hU⟩ => (exists_center_iso h hU).nonempty⟩
  rintro ⟨e⟩
  let f := (Center.forget Line).mapIso e
  refine ⟨Pointed.deg_eq_of_iso f, fun U => ?_⟩
  have h1 := congrArg Pointed.scalar (e.hom.comm U)
  have h2 : Pointed.scalar f.hom * Pointed.scalar f.inv = 1 := by
    rw [← Pointed.scalar_comp, f.hom_inv_id, Pointed.scalar_id]
  simp only [Pointed.scalar_comp, Pointed.scalar_whiskerLeft, Pointed.scalar_whiskerRight] at h1
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h2) ((mul_comm _ _).trans h1.symm)

/-- A line in the centre is the unit object for the pair `(0, 1)`. -/
theorem nonempty_centralLine_iso_unit_iff {p : ℤ × ℚˣ} :
    Nonempty (centralLine p ≅ 𝟙_ (Center Line)) ↔ p.1 = 0 ∧ p.2 = 1 := by
  have h1 (U : Line) : Pointed.scalar ((𝟙_ (Center Line)).2.β U).hom = 1 :=
    (Pointed.scalar_comp (λ_ U).hom (ρ_ U).inv).trans (by simp)
  have h2 (U : Line) : Pointed.scalar ((centralLine p).2.β U).hom = ↑(p.2 ^ U.deg) := rfl
  simp only [nonempty_center_iso_iff, h1, h2, Units.val_eq_one]
  exact and_congr_right fun _ => ⟨fun h => by simpa using h (line 1), fun h U => by simp [h]⟩

/-- Tensor products of lines in the centre. -/
theorem nonempty_centralLine_iso_tensor_iff {p q s : ℤ × ℚˣ} :
    Nonempty (centralLine s ≅ centralLine p ⊗ centralLine q) ↔
      s.1 = p.1 + q.1 ∧ s.2 = p.2 * q.2 := by
  have h1 (U : Line) : Pointed.scalar ((centralLine p ⊗ centralLine q).2.β U).hom =
      ↑((p.2 * q.2) ^ U.deg) := by
    simp [centralLine, mul_zpow, mul_comm]
  have h2 (U : Line) : Pointed.scalar ((centralLine s).2.β U).hom = ↑(s.2 ^ U.deg) := rfl
  simp only [nonempty_center_iso_iff, h1, h2, Units.val_inj]
  exact and_congr_right fun _ => ⟨fun h => by simpa using h (line 1), fun h U => by simp [h]⟩

/-- The dimension of a line in the centre. -/
theorem scalar_dim_centralLine (a : ℚˣ) (p : ℤ × ℚˣ) :
    letI := pivotal a
    Pointed.scalar (PivotalCategoryB.dim (centralLine p).1) = ↑(a ^ p.1)⁻¹ :=
  scalar_dim_pointed (fun n : ℤ => a ^ n) (zpow_add a) (line p.1)

/-- The twist of a line in the centre. -/
theorem scalar_twist_centralLine (a : ℚˣ) (p : ℤ × ℚˣ) :
    letI := pivotal a
    Pointed.scalar (partialTracePlus PivotalCategoryB.pivotalNatIso
      (β_ (centralLine p) (centralLine p)).hom.f) = ↑(p.2 ^ p.1) * (a : ℚ) ^ p.1 :=
  let _ := pivotal a
  scalar_partialTracePlus a _

/-- The double braidings of lines in the centre. -/
theorem braiding_braiding_centralLine_iff {p q : ℤ × ℚˣ} :
    (β_ (centralLine p) (centralLine q)).hom ≫ (β_ (centralLine q) (centralLine p)).hom = 𝟙 _ ↔
      p.2 ^ q.1 * q.2 ^ p.1 = 1 :=
  ⟨fun h => Units.ext ((Pointed.scalar_comp _ _).symm.trans
    (congrArg (fun f => Pointed.scalar f.f) h)), fun h => Center.ext _ _ (Pointed.hom_ext
      ((Pointed.scalar_comp _ _).trans (congrArg Units.val h)))⟩

/-- Lines in the centre whose pairs depend multiplicatively on the elements of an abelian group are
the values of a monoidal functor. -/
theorem nonempty_monoidal_centralLine {Z : Type*} [AddCommGroup Z] {p : Z → ℤ × ℚˣ}
    (hp : ∀ s t, p (s + t) = ((p s).1 + (p t).1, (p s).2 * (p t).2)) :
    Nonempty (Discrete.functor fun t => centralLine (p t)).Monoidal := by
  have h0 : (p 0).1 = 0 ∧ (p 0).2 = 1 := by
    simpa [Prod.ext_iff] using (congrArg p (add_zero (0 : Z))).symm.trans (hp 0 0)
  have hunit := nonempty_center_iso_iff.1 (nonempty_centralLine_iso_unit_iff.2 h0)
  obtain ⟨e, he⟩ : ∃ e : 𝟙_ (Center Line) ≅ centralLine (p 0), Pointed.scalar e.hom.f = 1 :=
    exists_center_iso hunit.1.symm fun U => (hunit.2 U).symm
  have hμ (s t : Z) : ∃ e : centralLine (p s) ⊗ centralLine (p t) ≅ centralLine (p (s + t)),
      Pointed.scalar e.hom.f = 1 := by
    have h := nonempty_center_iso_iff.1 (nonempty_centralLine_iso_tensor_iff.2
      ⟨congrArg Prod.fst (hp s t), congrArg Prod.snd (hp s t)⟩)
    exact exists_center_iso h.1.symm fun U => (h.2 U).symm
  choose μ hμ using hμ
  have hcomp {E F G : Center Line} (f : E ⟶ F) (g : F ⟶ G) :
      Pointed.scalar (f ≫ g).f = Pointed.scalar f.f * Pointed.scalar g.f := Pointed.scalar_comp _ _
  have hleft {E F G : Center Line} (f : F ⟶ G) :
      Pointed.scalar (E ◁ f).f = Pointed.scalar f.f := Pointed.scalar_whiskerLeft _ _
  have hright {E F G : Center Line} (f : E ⟶ F) :
      Pointed.scalar (f ▷ G).f = Pointed.scalar f.f := Pointed.scalar_whiskerRight _ _
  have hcast {E F : Center Line} (h : E = F) : Pointed.scalar (eqToHom h).f = 1 := by
    subst h
    rfl
  refine Discrete.nonempty_monoidal_functor _ e μ (fun s t u => ?_) (fun s => ?_) (fun s => ?_) <;>
    refine Center.ext _ _ (Pointed.hom_ext ?_) <;>
    simp only [hcomp, hleft, hright, hcast, hμ, he, mul_one]
  · simp
  · rfl
  · rfl

/-- Pairs that depend multiplicatively on the elements of an abelian group are the powers of one of
them when only that of `0` has the degree `0`. -/
theorem exists_range_eq {Z : Type*} [AddCommGroup Z] {p : Z → ℤ × ℚˣ}
    (hp : ∀ s t, p (s + t) = ((p s).1 + (p t).1, (p s).2 * (p t).2))
    (h0 : ∀ t, (p t).1 = 0 → t = 0) :
    ∃ t, Set.range p = Set.range fun n : ℤ => ((p t).1 * n, (p t).2 ^ n) := by
  let f : Z →+ ℤ × Additive ℚˣ := .mk' p hp
  obtain ⟨m, hm⟩ := Int.subgroup_cyclic ((AddMonoidHom.fst ℤ _).comp f).range
  obtain ⟨t, rfl⟩ : m ∈ ((AddMonoidHom.fst ℤ _).comp f).range :=
    hm ▸ AddSubgroup.mem_closure_singleton_self m
  have key (n : ℤ) : p (n • t) = ((p t).1 * n, (p t).2 ^ n) :=
    (map_zsmul f n t).trans (Prod.ext (mul_comm n (p t).1) rfl)
  refine ⟨t, Set.ext fun q => ⟨?_, ?_⟩⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨n, hn⟩ := AddSubgroup.mem_closure_singleton.1 (hm ▸ ⟨s, rfl⟩ :
      ((AddMonoidHom.fst ℤ _).comp f) s ∈ AddSubgroup.closure {((AddMonoidHom.fst ℤ _).comp f) t})
    refine ⟨n, (key n).symm.trans (congrArg p (sub_eq_zero.1 (h0 _ ?_)))⟩
    rw [← map_zsmul] at hn
    exact (map_sub ((AddMonoidHom.fst ℤ _).comp f) _ _).trans (sub_eq_zero.2 hn)
  · rintro ⟨n, rfl⟩
    exact ⟨n • t, key n⟩

/-- A line is the tensor product of another one with a line of a pair `(m t, x ^ t)` when the
degrees agree modulo `m`. -/
theorem exists_centralLines_iff {m : ℤ} {x : ℚˣ} {i j : ℤ} :
    (∃ E, centralLines (Set.range fun t : ℤ => (m * t, x ^ t)) E ∧
      Nonempty (line i ≅ E.1 ⊗ line j)) ↔ ∃ t : ℤ, Nonempty (line i ≅ line (m * t) ⊗ line j) := by
  constructor
  · rintro ⟨_, ⟨⟨_, t, rfl⟩⟩, e⟩
    exact ⟨t, e⟩
  · rintro ⟨t, e⟩
    exact ⟨_, centralLines_centralLine ⟨t, rfl⟩, e⟩

end FurtherNotions
