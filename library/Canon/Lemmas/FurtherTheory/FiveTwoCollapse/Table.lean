import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff
import Canon.TuraevViro.GluedTetrahedra

/-!
# Spaces glued by a table

A table lists the partner of each side of finitely many tetrahedra.  A space is glued by the table
when it is the quotient of the tetrahedra by the gluings that keep the order of the vertices.

## Main results

* `FurtherTheory.TableGluing.exists_lift`: maps from the tetrahedra that agree on partners.
* `FurtherTheory.TableGluing.t2Space`, `FurtherTheory.TableGluing.compactSpace`.
* `FurtherTheory.tableGluing_gluedSpace`: the space glued from tetrahedra, none cut off.
-/

noncomputable section

open Topology

namespace FurtherTheory

/-- One gluing of the table `p` of `n` tetrahedra: the point of the side `a` of a tetrahedron with
coordinates `u` at the other vertices is glued to the point of the partner side with these
coordinates, in the same order. -/
def TableStep {n : ℕ} (p : Fin n → Fin 4 → Fin n × Fin 4)
    (x y : Fin n × stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ (a : Fin 4) (u : Fin 3 → ℝ), (x.2 : Fin 4 → ℝ) = a.insertNth 0 u ∧ y.1 = (p x.1 a).1 ∧
    (y.2 : Fin 4 → ℝ) = (p x.1 a).2.insertNth 0 u

/-- The map `π` from the tetrahedra shows the space `S` as glued by the table `p`. -/
structure TableGluing {n : ℕ} (p : Fin n → Fin 4 → Fin n × Fin 4) {S : Type*} [TopologicalSpace S]
    (π : Fin n × stdSimplex ℝ (Fin 4) → S) : Prop where
  /-- The space is a quotient of the tetrahedra. -/
  isQuotientMap : IsQuotientMap π
  /-- Points are identified by chains of gluings. -/
  eq_iff : ∀ x y, π x = π y ↔ Relation.EqvGen (TableStep p) x y

namespace TableGluing

variable {n : ℕ} {p : Fin n → Fin 4 → Fin n × Fin 4} {S : Type*} [TopologicalSpace S]
  {π : Fin n × stdSimplex ℝ (Fin 4) → S}

/-- Glued points have the same image. -/
theorem eq_of_step (h : TableGluing p π) {x y} (hxy : TableStep p x y) : π x = π y :=
  (h.eq_iff x y).2 (.rel _ _ hxy)

/-- A map from the tetrahedra that agrees on glued points is a map from the space. -/
theorem exists_lift (h : TableGluing p π) {C : Type*} (F : Fin n × stdSimplex ℝ (Fin 4) → C)
    (hF : ∀ x y, TableStep p x y → F x = F y) : ∃ g : S → C, ∀ x, g (π x) = F x := by
  have key : ∀ x y, π x = π y → F x = F y := fun x y hxy => by
    have := (h.eq_iff x y).1 hxy
    induction this with
    | rel x y h => exact hF x y h
    | refl x => rfl
    | symm x y h' ih => exact (ih ((h.eq_iff _ _).2 h')).symm
    | trans x y z h1 h2 ih1 ih2 =>
      exact (ih1 ((h.eq_iff _ _).2 h1)).trans (ih2 ((h.eq_iff _ _).2 h2))
  refine ⟨fun s => F (Function.surjInv h.isQuotientMap.surjective s), fun x => key _ _ ?_⟩
  exact Function.surjInv_eq h.isQuotientMap.surjective _

end TableGluing

/-- The gluing of tetrahedra with the face pairings of a table, keeping the order of the
vertices. -/
def tetrahedralGluing {n : ℕ} (p : Fin n → Fin 4 → Fin n × Fin 4)
    (hp : ∀ k a, p (p k a).1 (p k a).2 = (k, a)) (hne : ∀ k a, p k a ≠ (k, a)) :
    TetrahedralGluing (Fin n) where
  partner f := p f.1 f.2
  vertexMap f := (finSuccEquiv' f.2).trans (finSuccEquiv' (p f.1 f.2).2).symm
  partner_partner f := hp f.1 f.2
  partner_ne f := hne f.1 f.2
  vertexMap_self f := by simp
  vertexMap_partner f := by
    simp only [hp]
    rfl

namespace TableGluing
variable {n : ℕ} {p : Fin n → Fin 4 → Fin n × Fin 4} {S : Type*} [TopologicalSpace S]
  {π : Fin n × stdSimplex ℝ (Fin 4) → S}

theorem compactSpace (h : TableGluing p π) : CompactSpace S :=
  h.isQuotientMap.surjective.compactSpace h.isQuotientMap.continuous

theorem glued_iff (hp : ∀ k a, p (p k a).1 (p k a).2 = (k, a)) (hne : ∀ k a, p k a ≠ (k, a))
    (x y : Σ _ : Fin n, stdSimplex ℝ (Fin 4)) :
    (tetrahedralGluing p hp hne).Glued x y ↔ TableStep p (x.1, x.2) (y.1, y.2) := by
  constructor
  · rintro ⟨a, hx, hy, hc⟩
    refine ⟨a, fun i => x.2 (a.succAbove i), ?_, hy.symm, ?_⟩
    · ext i
      obtain rfl | ⟨j, rfl⟩ := a.eq_self_or_eq_succAbove i
      · simpa using hx
      · simp
    · ext i
      obtain hi | ⟨j, hi⟩ := (p x.1 a).2.eq_self_or_eq_succAbove i
      · have := hc a
        simp only [tetrahedralGluing, Equiv.trans_apply, finSuccEquiv'_at,
          finSuccEquiv'_symm_none] at this
        simp [hi, this, hx]
      · have := hc (a.succAbove j)
        simp only [tetrahedralGluing, Equiv.trans_apply, finSuccEquiv'_succAbove,
          finSuccEquiv'_symm_some] at this
        simp [hi, this]
  · rintro ⟨a, u, hx, hy, hu⟩
    refine ⟨a, by simp_all, hy.symm, fun c => ?_⟩
    simp only at hx hu
    rw [hx, hu]
    obtain rfl | ⟨j, rfl⟩ := a.eq_self_or_eq_succAbove c
    · simp [tetrahedralGluing]
    · simp [tetrahedralGluing]

theorem t2Space (h : TableGluing p π) (hp : ∀ k a, p (p k a).1 (p k a).2 = (k, a))
    (hne : ∀ k a, p k a ≠ (k, a)) : T2Space S := by
  let G := tetrahedralGluing p hp hne
  obtain ⟨g, hg⟩ := h.exists_lift (C := G.space) (fun x => Quot.mk _ ⟨x.1, x.2⟩)
    fun x y hxy => Quot.sound ((glued_iff hp hne _ _).2 hxy)
  have hinj : Function.Injective g := fun s s' hs => by
    obtain ⟨x, rfl⟩ := h.isQuotientMap.surjective s
    obtain ⟨y, rfl⟩ := h.isQuotientMap.surjective s'
    rw [hg, hg] at hs
    have key : ∀ x y : Σ _ : Fin n, stdSimplex ℝ (Fin 4), Relation.EqvGen G.Glued x y →
        π (x.1, x.2) = π (y.1, y.2) := fun x y h' => by
      induction h' with
      | rel x y h' => exact h.eq_of_step ((glued_iff hp hne _ _).1 h')
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih ih' => exact ih.trans ih'
    exact key _ _ (Quot.eqvGen_exact hs)
  have hcont : Continuous g := by
    rw [h.isQuotientMap.continuous_iff, show g ∘ π = _ from funext hg]
    refine continuous_quot_mk.comp ?_
    rw [continuous_prod_of_discrete_left]
    exact fun a => continuous_sigmaMk (σ := fun _ : Fin n => stdSimplex ℝ (Fin 4)) (i := a)
  have := G.t2Space_space
  exact T2Space.of_injective_continuous hinj hcont

end TableGluing

open TuraevViro

variable {n : ℕ} {p : Fin n → Fin 4 → Fin n × Fin 4} {Tet Face : Type} {side : Face × Bool ≃ Tet × Fin 4}
  {perm : Face → Equiv.Perm (Fin 4)} {ideal : Tet → Fin 4 → Prop}

/-- The tetrahedra of a table, as those from which a space is glued with none cut off. -/
def tetrahedraHomeomorph (hI : ∀ t a, ¬ ideal t a) (τ : Fin n ≃ Tet) :
    Fin n × stdSimplex ℝ (Fin 4) ≃ₜ Σ t, truncatedTetrahedron (ideal t) where
  toFun x := ⟨τ x.1, x.2, x.2.2, fun a h => absurd h (hI _ a)⟩
  invFun y := (τ.symm y.1, ⟨y.2, y.2.2.1⟩)
  left_inv x := Prod.ext (by simp) rfl
  right_inv y := Sigma.subtype_ext (by simp) rfl
  continuous_toFun := by
    rw [continuous_prod_of_discrete_left]
    exact fun k => (continuous_sigmaMk (σ := fun t => truncatedTetrahedron (ideal t))
      (i := τ k)).comp (Continuous.subtype_mk (p := (· ∈ truncatedTetrahedron (ideal (τ k))))
        (f := fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ)) continuous_subtype_val
        fun x => ⟨x.2, fun a h => absurd h (hI _ a)⟩)
  continuous_invFun := continuous_sigma fun t =>
    (continuous_const (y := τ.symm t)).prodMk (Continuous.subtype_mk
      (p := (· ∈ stdSimplex ℝ (Fin 4)))
      (f := fun x : truncatedTetrahedron (ideal t) => (x : Fin 4 → ℝ)) continuous_subtype_val
      fun x => x.2.1)

theorem tableStep_of_glueStep (hI : ∀ t a, ¬ ideal t a) (τ : Fin n ≃ Tet)
    (hapex : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2)
    (hside : ∀ f, p (τ.symm (side (f, false)).1) (side (f, false)).2 =
      (τ.symm (side (f, true)).1, (side (f, true)).2))
    (hperm : ∀ f k, perm f ((side (f, false)).2.succAbove k) = (side (f, true)).2.succAbove k)
    {x y} (h : GlueStep side perm ideal (tetrahedraHomeomorph hI τ x)
      (tetrahedraHomeomorph hI τ y)) : TableStep p x y := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  replace h2 : x.2 (side (f, false)).2 = 0 := h2
  replace h4 : (y.2 : Fin 4 → ℝ) = (x.2 : Fin 4 → ℝ) ∘ (perm f).symm := h4
  have e1 : x.1 = τ.symm (side (f, false)).1 := by rw [← h1]; exact (τ.symm_apply_apply _).symm
  have e3 : y.1 = τ.symm (side (f, true)).1 := by rw [← h3]; exact (τ.symm_apply_apply _).symm
  refine ⟨(side (f, false)).2, fun i => x.2 ((side (f, false)).2.succAbove i), ?_, ?_, ?_⟩
  · ext i
    obtain rfl | ⟨j, rfl⟩ := (side (f, false)).2.eq_self_or_eq_succAbove i
    · simpa using h2
    · simp
  · rw [e1, e3, hside]
  · rw [e1, hside]
    have h4' : ∀ i, y.2 (perm f i) = x.2 i := fun i => by
      have := congrFun h4 (perm f i)
      simpa using this
    ext i
    obtain hi | ⟨j, hi⟩ := (side (f, true)).2.eq_self_or_eq_succAbove i
    · rw [hi, Fin.insertNth_apply_same, ← hapex]
      exact (h4' _).trans h2
    · rw [hi, Fin.insertNth_apply_succAbove, ← hperm]
      exact h4' _

theorem glueStep_of_tableStep (hI : ∀ t a, ¬ ideal t a) (τ : Fin n ≃ Tet)
    (hp : ∀ k a, p (p k a).1 (p k a).2 = (k, a))
    (hapex : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2)
    (hside : ∀ f, p (τ.symm (side (f, false)).1) (side (f, false)).2 =
      (τ.symm (side (f, true)).1, (side (f, true)).2))
    (hperm : ∀ f k, perm f ((side (f, false)).2.succAbove k) = (side (f, true)).2.succAbove k)
    {x y} (h : TableStep p x y) :
    GlueStep side perm ideal (tetrahedraHomeomorph hI τ x) (tetrahedraHomeomorph hI τ y) ∨
    GlueStep side perm ideal (tetrahedraHomeomorph hI τ y) (tetrahedraHomeomorph hI τ x) := by
  obtain ⟨a, u, hx, hy, hu⟩ := h
  obtain ⟨⟨f, b⟩, hf⟩ := side.surjective (τ x.1, a)
  have hf1 := congrArg Prod.fst hf
  have hf2 := congrArg Prod.snd hf
  simp only at hf1 hf2
  cases b
  · left
    have hs := hside f
    rw [hf1, hf2, Equiv.symm_apply_apply] at hs
    refine ⟨f, hf1.symm, ?_, ?_, ?_⟩
    · show (x.2 : Fin 4 → ℝ) _ = 0
      rw [hf2, hx]; simp
    · show τ y.1 = _
      rw [hy, hs]; simp
    · show (y.2 : Fin 4 → ℝ) = (x.2 : Fin 4 → ℝ) ∘ _
      rw [Equiv.eq_comp_symm, hu, hx, hs]
      ext i
      obtain rfl | ⟨j, rfl⟩ := a.eq_self_or_eq_succAbove i
      · have := hapex f
        rw [hf2] at this
        simp [this]
      · have := hperm f j
        rw [hf2] at this
        simp [this]
  · right
    have hs := hside f
    rw [hf1, hf2, Equiv.symm_apply_apply] at hs
    have hs' := hp (τ.symm (side (f, false)).1) (side (f, false)).2
    rw [hs] at hs'
    simp only at hs'
    refine ⟨f, ?_, ?_, hf1.symm, ?_⟩
    · show τ y.1 = _
      rw [hy, hs']; simp
    · show (y.2 : Fin 4 → ℝ) _ = 0
      rw [hu, hs']; simp
    · show (x.2 : Fin 4 → ℝ) = (y.2 : Fin 4 → ℝ) ∘ _
      rw [Equiv.eq_comp_symm, hu, hx, hs']
      ext i
      obtain hi | ⟨j, hi⟩ := (side (f, false)).2.eq_self_or_eq_succAbove i
      · have := hapex f
        rw [hf2] at this
        simp [hi, this]
      · have := hperm f j
        rw [hf2] at this
        simp [hi, this]

/-- A space glued from tetrahedra, none cut off, with the face pairings of a table and keeping the
order of the vertices, is glued by the table. -/
theorem tableGluing_gluedSpace (hI : ∀ t a, ¬ ideal t a) (τ : Fin n ≃ Tet)
    (hp : ∀ k a, p (p k a).1 (p k a).2 = (k, a))
    (hapex : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2)
    (hside : ∀ f, p (τ.symm (side (f, false)).1) (side (f, false)).2 =
      (τ.symm (side (f, true)).1, (side (f, true)).2))
    (hperm : ∀ f k, perm f ((side (f, false)).2.succAbove k) = (side (f, true)).2.succAbove k) :
    TableGluing p fun x => (Quot.mk _ (tetrahedraHomeomorph hI τ x) : GluedSpace side perm ideal) where
  isQuotientMap := isQuotientMap_quot_mk.comp (tetrahedraHomeomorph hI τ).isQuotientMap
  eq_iff x y := by
    constructor
    · intro h
      have key : ∀ q r, Relation.EqvGen (GlueStep side perm ideal) q r →
          Relation.EqvGen (TableStep p) ((tetrahedraHomeomorph hI τ).symm q)
            ((tetrahedraHomeomorph hI τ).symm r) := fun q r h => by
        induction h with
        | rel q r h => exact .rel _ _ (tableStep_of_glueStep hI τ hapex hside hperm (by simpa using h))
        | refl q => exact .refl _
        | symm q r _ ih => exact .symm _ _ ih
        | trans q r s _ _ ih ih' => exact .trans _ _ _ ih ih'
      simpa using key _ _ (Quot.eqvGen_exact h)
    · intro h
      induction h with
      | rel x y h =>
        rcases glueStep_of_tableStep hI τ hp hapex hside hperm h with h | h
        · exact Quot.sound h
        · exact (Quot.sound h).symm
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih ih' => exact ih.trans ih'

end FurtherTheory

end
