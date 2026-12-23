/-
Orbibundles carried along homeomorphisms.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Count.Orbit
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.IntegrationCycle

/-!
# Copies of orbibundles

An orbibundle is carried along homeomorphisms of the base and of the total space, to spaces which
may lie in another universe.  The orders of the groups of automorphisms and the non-degenerate
zeros of maps stay the same.

## Main definitions

* `GromovWitten.Orbibundle.mapHomeomorph`: the orbibundle carried along homeomorphisms.

## Main results

* `GromovWitten.Orbibundle.small_total`: the total space over a small space is small.
* `GromovWitten.Orbibundle.stabilizerCard_mapHomeomorph`.
* `GromovWitten.Orbibundle.IsRegularZero.mapHomeomorph`.
-/

open Set Topology StableMappingClass.Moduli

universe u v

noncomputable section

namespace GromovWitten.Orbibundle

variable {D r : ℕ} {B : Type u} [TopologicalSpace B] {chart : B → OrbifoldChart D B}
  {w : Fin r → ℕ} (E : Orbibundle chart w)

/-- The total space over a small space is small. -/
theorem small_total [Small.{v} B] : Small.{v} E.Total :=
  small_of_surjective (f := fun q : B × (Fin r → ℂ) => (E.chartAt q.1).toFun (0, q.2)) fun x =>
    let ⟨y, hy⟩ := E.exists_eq x
    ⟨(E.proj x, y), hy⟩

variable {B' T : Type v} [TopologicalSpace B'] [TopologicalSpace T]

/-- **The orbibundle carried along homeomorphisms** of the base and of the total space. -/
def mapHomeomorph (e : B ≃ₜ B') (i : E.Total ≃ₜ T) :
    Orbibundle (fun y => (chart (e.symm y)).mapHomeomorph e) w where
  Total := T
  proj := ⟨fun x => e (E.proj (i.symm x)), by fun_prop⟩
  zero := ⟨fun y => i (E.zero (e.symm y)), by fun_prop⟩
  scale t x := i (E.scale t (i.symm x))
  chartAt y :=
    { source := (E.chartAt (e.symm y)).source
      isOpen_source := (E.chartAt (e.symm y)).isOpen_source
      convex_source := (E.chartAt (e.symm y)).convex_source
      zero_mem := (E.chartAt (e.symm y)).zero_mem
      source_subset := (E.chartAt (e.symm y)).source_subset
      act_mem := (E.chartAt (e.symm y)).act_mem
      rep := (E.chartAt (e.symm y)).rep
      toFun := i ∘ (E.chartAt (e.symm y)).toFun
      continuousOn := i.continuous.comp_continuousOn (E.chartAt (e.symm y)).continuousOn
      isOpen_image := fun O hO hOo => by
        rw [image_comp]
        exact i.isOpenMap _ ((E.chartAt (e.symm y)).isOpen_image O hO hOo)
      eq_iff := fun u hu u' hu' z z' =>
        i.injective.eq_iff.trans ((E.chartAt (e.symm y)).eq_iff u hu u' hu' z z')
      proj_apply := fun u hu z => congrArg e ((congrArg E.proj (i.symm_apply_apply _)).trans
        ((E.chartAt (e.symm y)).proj_apply u hu z)) }
  apply_zero y := (congrArg e (E.apply_zero _)).trans (e.apply_symm_apply y)
  exists_eq x := by
    obtain ⟨y, hy⟩ := E.exists_toFun_eq (b := e.symm (e (E.proj (i.symm x))))
      (E.chartAt _).zero_mem (x := i.symm x)
      ((e.symm_apply_apply _).symm.trans (E.apply_zero _).symm)
    exact ⟨y, (congrArg i hy).trans (i.apply_symm_apply x)⟩
  zero_apply y u hu := congrArg i ((congrArg E.zero (e.symm_apply_apply _)).trans
    (E.zero_apply _ u hu))
  scale_apply y u hu t z := congrArg i ((congrArg (E.scale t) (i.symm_apply_apply _)).trans
    (E.scale_apply _ u hu t z))
  exists_linear y y' u hu u' hu' h :=
    (E.exists_linear _ _ u hu u' hu' (e.injective h)).imp fun _ hA z => congrArg i (hA z)
  weight_pos := E.weight_pos

/-- The orders of the groups of automorphisms are kept. -/
theorem stabilizerCard_mapHomeomorph (e : B ≃ₜ B') (i : E.Total ≃ₜ T) (x : E.Total) :
    (E.mapHomeomorph e i).stabilizerCard (i x) = E.stabilizerCard x := by
  have hb : E.proj x = e.symm (e (E.proj x)) := (e.symm_apply_apply _).symm
  have h := E.card_fibre_mul_stabilizerCard hb
  have h' := (E.mapHomeomorph e i).card_fibre_mul_stabilizerCard (x := i x) (b := e (E.proj x))
    (congrArg (e ∘ E.proj) (i.symm_apply_apply x))
  have hs : ((E.mapHomeomorph e i).chartAt (e (E.proj x))).total.map ⁻¹' {i x} =
      (E.chartAt (e.symm (e (E.proj x)))).total.map ⁻¹' {x} := by
    ext q
    exact i.injective.eq_iff
  have hpos : 0 < Nat.card (chart (e.symm (e (E.proj x)))).G := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right (h ▸ hpos))
    (((congrArg (ncard · * _) hs).symm.trans h').trans h.symm)

variable {E} {s : ℕ} {w' : Fin s → ℕ} {F : Orbibundle chart w'} {T' : Type v} [TopologicalSpace T']

/-- Non-degenerate zeros are carried to non-degenerate zeros. -/
theorem IsRegularZero.mapHomeomorph {Ψ : E.Total → F.Total} {x : E.Total}
    (h : E.IsRegularZero F Ψ x) (e : B ≃ₜ B') (i : E.Total ≃ₜ T) (j : F.Total ≃ₜ T') :
    (E.mapHomeomorph e i).IsRegularZero (F.mapHomeomorph e j) (fun z => j (Ψ (i.symm z))) (i x) := by
  suffices key : ∀ b, b = E.proj x → ∃ (y : Fin r → ℂ) (N : Set ((Fin D → ℂ) × (Fin r → ℂ)))
      (L : (Fin D → ℂ) × (Fin r → ℂ) → (Fin s → ℂ)),
      i ((E.chartAt b).toFun (0, y)) = i x ∧ IsOpen N ∧ (0, y) ∈ N ∧
        N ⊆ ((E.chartAt b).source ∩ (F.chartAt b).source) ×ˢ univ ∧
        ContinuousOn L N ∧ HasDegreeOneAt L (0, y) ∧
        ∀ q ∈ N, j (Ψ (i.symm (i ((E.chartAt b).toFun q)))) = j ((F.chartAt b).toFun (q.1, L q)) from
    key _ ((e.symm_apply_apply _).trans (congrArg E.proj (i.symm_apply_apply x)))
  rintro _ rfl
  obtain ⟨y, N, L, hy, hNo, hyN, hN, hLc, hL, hΨ⟩ := h
  exact ⟨y, N, L, congrArg i hy, hNo, hyN, hN, hLc, hL, fun q hq => congrArg j
    ((congrArg Ψ (i.symm_apply_apply _)).trans (hΨ q hq))⟩

end GromovWitten.Orbibundle
