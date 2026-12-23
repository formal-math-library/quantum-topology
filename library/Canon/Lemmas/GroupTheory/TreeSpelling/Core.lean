/-
Finite cores of finitely generated groups acting on trees.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.FreeTree
import Canon.Lemmas.GroupTheory.TreeSpelling.LocallyIndicable
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

/-!
# Finite cores of finitely generated groups acting on trees

Let a finitely generated group `H` act on a tree, freely on the edges, with locally indicable
stabilisers of the vertices.  A core is a finite set of orbits of edges whose union is connected.
The vertex classes with non-trivial stabiliser in `H` are special.

If some finite family of elements detects all rational characters of `H`, then the edges and the
special vertices of a core together are fewer than the vertices and the family together.  Each
special class gives a character, as `H` retracts onto the stabiliser of a vertex, and each edge
class gives one through its potential.

## Main results

* `TreeSpelling.FreeTree.exists_retraction`: retraction onto the stabiliser of a vertex.
* `TreeSpelling.Core.card_le`: the count.
* `TreeSpelling.exists_core`: cores through given vertices.

This file contains lemmas and auxiliary definitions only.
-/

namespace TreeSpelling

open NormalSurfaces.Haken Finset

variable {G E V : Type*} [Group G] [MulAction G E] [MulAction G V]

/-- The orbits of edges under `H`. -/
abbrev EdgeClass (H : Subgroup G) (E : Type*) [MulAction G E] :=
  Quotient (MulAction.orbitRel ↥H E)

/-- The orbit of a point under `H`. -/
abbrev cls (H : Subgroup G) {X : Type*} [MulAction G X] (x : X) :
    Quotient (MulAction.orbitRel ↥H X) := Quotient.mk (MulAction.orbitRel ↥H X) x

theorem cls_eq_iff {H : Subgroup G} {X : Type*} [MulAction G X] {x y : X} :
    cls H x = cls H y ↔ ∃ h ∈ H, h • y = x := by
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨⟨h, hh⟩, e⟩ => ⟨h, hh, e⟩, fun ⟨h, hh, e⟩ => ⟨⟨h, hh⟩, e⟩⟩

theorem cls_smul {H : Subgroup G} {X : Type*} [MulAction G X] {h : G} (hh : h ∈ H) (x : X) :
    cls H (h • x) = cls H x := cls_eq_iff.2 ⟨h, hh, rfl⟩

namespace FreeTree

variable (T : FreeTree G E V)

/-- The class of an end of an edge class. -/
def endClass (H : Subgroup G) (q : EdgeClass H E) (b : Bool) :
    Quotient (MulAction.orbitRel ↥H V) :=
  Quotient.liftOn' q (fun e => cls H (T.ends e b)) fun e e' he => by
    obtain ⟨h, hh, rfl⟩ := cls_eq_iff.1 (Quotient.sound he : cls H e = cls H e')
    rw [T.ends_smul, cls_smul hh]

@[simp] theorem endClass_cls (H : Subgroup G) (e : E) (b : Bool) :
    T.endClass H (cls H e) b = cls H (T.ends e b) := rfl

open scoped Classical in
/-- The vertex classes at the ends of some edge classes. -/
noncomputable def classVerts (H : Subgroup G) (edges : Finset (EdgeClass H E)) :
    Finset (Quotient (MulAction.orbitRel ↥H V)) :=
  (edges ×ˢ (univ : Finset Bool)).image fun p => T.endClass H p.1 p.2

theorem mem_classVerts {H : Subgroup G} {edges : Finset (EdgeClass H E)}
    {q : Quotient (MulAction.orbitRel ↥H V)} :
    q ∈ T.classVerts H edges ↔ ∃ e b, cls H e ∈ edges ∧ cls H (T.ends e b) = q := by
  classical
  simp only [classVerts, mem_image, mem_product, mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨a, b, ha, hb⟩
    induction a using Quotient.inductionOn' with
    | h e => exact ⟨e, b, ha, hb⟩
  · rintro ⟨e, b, he, hb⟩
    exact ⟨cls H e, b, he, hb⟩

end FreeTree

/-- A finite non-empty set of edge classes that contains each path between its vertices. -/
structure Core (T : FreeTree G E V) (H : Subgroup G) where
  /-- The classes of the edges. -/
  edges : Finset (EdgeClass H E)
  nonempty : edges.Nonempty
  convex : ∀ x y, cls H x ∈ T.classVerts H edges → cls H y ∈ T.classVerts H edges →
    ∀ e ∈ (T.path x y).map Prod.fst, cls H e ∈ edges

namespace Core

variable {T : FreeTree G E V} {H : Subgroup G} (C : Core T H)

/-- The classes of the vertices. -/
noncomputable def verts : Finset (Quotient (MulAction.orbitRel ↥H V)) := T.classVerts H C.edges

open scoped Classical in
/-- The vertex classes with non-trivial stabiliser. -/
noncomputable def special : Finset (Quotient (MulAction.orbitRel ↥H V)) :=
  C.verts.filter fun q => ∃ v, cls H v = q ∧ ∃ h ∈ H, h • v = v ∧ h ≠ 1

theorem mem_special {v : V} :
    cls H v ∈ C.special ↔ cls H v ∈ C.verts ∧ ∃ h ∈ H, h • v = v ∧ h ≠ 1 := by
  classical
  simp only [special, mem_filter, and_congr_right_iff]
  intro _
  refine ⟨fun ⟨w, hw, h, hh, hfix, hne⟩ => ?_, fun h => ⟨v, rfl, h⟩⟩
  obtain ⟨k, hk, rfl⟩ := cls_eq_iff.1 hw
  refine ⟨k⁻¹ * h * k, mul_mem (mul_mem (inv_mem hk) hh) hk, ?_, fun he => hne ?_⟩
  · rw [mul_smul, mul_smul, hfix, inv_smul_smul]
  · rwa [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at he

theorem ends_mem_verts {e : E} (he : cls H e ∈ C.edges) (b : Bool) :
    cls H (T.ends e b) ∈ C.verts :=
  T.mem_classVerts.2 ⟨e, b, he, rfl⟩

/-- The stabiliser of a vertex outside the special classes is trivial. -/
theorem eq_one_of_smul_eq {v : V} (hv : cls H v ∈ C.verts) (hs : cls H v ∉ C.special) {h : G}
    (hh : h ∈ H) (hfix : h • v = v) : h = 1 :=
  by_contra fun hne => hs (C.mem_special.2 ⟨hv, h, hh, hfix, hne⟩)

end Core

/-- **Retraction.**  A group acting on a tree, freely on the edges, retracts onto the stabiliser
of a vertex, killing the stabilisers of the vertices outside its orbit. -/
theorem FreeTree.exists_retraction (T : FreeTree G E V) (H : Subgroup G) (v : V) :
    ∃ ρ : ↥H →* ↥(MulAction.stabilizer ↥H v),
      (∀ b : ↥(MulAction.stabilizer ↥H v), ρ b = b) ∧
      ∀ w, cls H w ≠ cls H v → ∀ h : ↥H, h • w = w → ρ h = 1 := by
  classical
  set B := MulAction.stabilizer ↥H v
  let s : V → ↥H := fun x =>
    if x = v then 1 else if h : ∃ k : ↥H, k • v = x then h.choose else 1
  have hs : ∀ x, (∃ k : ↥H, k • v = x) → s x • v = x := fun x hx => by
    by_cases hxv : x = v
    · simp [s, hxv]
    · simp only [s, if_neg hxv, dif_pos hx]
      exact hx.choose_spec
  have horb : ∀ (h : ↥H) x, (∃ k : ↥H, k • v = h • x) ↔ ∃ k : ↥H, k • v = x := fun h x =>
    ⟨fun ⟨k, hk⟩ => ⟨h⁻¹ * k, by rw [mul_smul, hk, inv_smul_smul]⟩,
      fun ⟨k, hk⟩ => ⟨h * k, by rw [mul_smul, hk]⟩⟩
  let σ : ↥H → V → ↥B := fun h x =>
    if hx : ∃ k : ↥H, k • v = x then
      ⟨(s (h • x))⁻¹ * h * s x, MulAction.mem_stabilizer_iff.2 (by
        rw [mul_smul, mul_smul, hs x hx, inv_smul_eq_iff, hs (h • x) ((horb h x).2 hx)])⟩
    else 1
  have hσ : ∀ h h' x, σ (h' * h) x = σ h' (h • x) * σ h x := by
    intro h h' x
    by_cases hx : ∃ k : ↥H, k • v = x
    · simp only [σ, dif_pos hx, dif_pos ((horb h x).2 hx)]
      apply Subtype.ext
      simp only [Subgroup.coe_mul, mul_smul]
      group
    · simp only [σ, dif_neg hx, dif_neg (mt (horb h x).1 hx), one_mul]
  have hd : ∀ e : E, ∃ d : ↥H, d • (cls H e).out = e := fun e => by
    obtain ⟨d, hd, he⟩ := cls_eq_iff.1 (Quotient.out_eq (cls H e)).symm
    exact ⟨⟨d, hd⟩, he⟩
  choose d hd using hd
  have hdmul : ∀ (h : ↥H) e, d (h • e) = h * d e := fun h e => Subtype.ext <| by
    refine T.smul_left_cancel (e := (cls H e).out) ?_
    have h₁ := hd (h • e)
    rw [show cls H (h • e) = cls H e from cls_smul h.2 e] at h₁
    show ((d (h • e) : G)) • _ = ((h * d e : ↥H) : G) • _
    rw [Subgroup.coe_mul, mul_smul]
    exact h₁.trans (congrArg (fun z => h • z) (hd e).symm)
  let c : E → ↥B := fun e => σ (d e) (T.ends (cls H e).out false) *
    (σ (d e) (T.ends (cls H e).out true))⁻¹
  obtain ⟨C, hC, -⟩ := T.exists_potential c
  have hends : ∀ (h : ↥H) (e : E) b, T.ends (h • e) b = h • T.ends e b := fun h e b =>
    T.ends_smul h e b
  have hc : ∀ (h : ↥H) e, c (h • e) = σ h (T.ends e false) * c e * (σ h (T.ends e true))⁻¹ := by
    intro h e
    have hout : ∀ b, d e • T.ends (cls H e).out b = T.ends e b := fun b => by
      rw [← hends, hd]
    simp only [c, show cls H (h • e) = cls H e from cls_smul h.2 e, hdmul, hσ, hout, mul_inv_rev,
      mul_assoc]
  let Q : ↥H → V → ↥B := fun h x => C (h • x) * σ h x * (C x)⁻¹
  have hQ : ∀ h x y, Q h x = Q h y := by
    intro h x y
    obtain ⟨l, hl⟩ := T.connected x y
    induction l generalizing x with
    | nil => obtain rfl : x = y := hl; rfl
    | cons t l ih =>
      have hstep : Q h (T.ends t.1 true) = Q h (T.ends t.1 false) := by
        simp only [Q, ← hends, hC, hc]
        group
      rw [← ih _ hl.2, ← hl.1]
      cases t.2 <;> simp [hstep]
  let ρ : ↥H →* ↥B := MonoidHom.mk' (fun h => (C v)⁻¹ * Q h v * C v) fun h' h => by
    have h₁ : Q (h' * h) v = Q h' (h • v) * Q h v := by
      simp only [Q, hσ, mul_smul]
      group
    rw [h₁, hQ h' (h • v) v]
    group
  refine ⟨ρ, fun b => ?_, fun w hw h hfix => ?_⟩
  · have hb : (b : ↥H) • v = v := b.2
    have hσb : σ b v = b := by
      simp only [σ, dif_pos (⟨1, one_smul _ _⟩ : ∃ k : ↥H, k • v = v)]
      apply Subtype.ext
      simp [hb, s]
    show (C v)⁻¹ * (C ((b : ↥H) • v) * σ b v * (C v)⁻¹) * C v = b
    rw [hb, hσb]
    group
  · have hσh : σ h w = 1 := by
      refine dif_neg ?_
      rintro ⟨k, hk⟩
      exact hw (cls_eq_iff.2 ⟨k, k.2, hk⟩)
    show (C v)⁻¹ * Q h v * C v = 1
    rw [hQ h v w]
    simp [Q, hfix, hσh]

/-- A special class gives a rational character that is non-zero on its stabiliser and vanishes on
the stabilisers of the other vertices. -/
theorem exists_character (T : FreeTree G E V) {H : Subgroup G} (hfg : H.FG)
    (hloc : ∀ v : V, IsLocallyIndicable ↥(MulAction.stabilizer G v)) {v : V} {b₀ : G}
    (hb₀ : b₀ ∈ H) (hfix : b₀ • v = v) (hne : b₀ ≠ 1) :
    ∃ η : ↥H → ℚ, (∀ a b, η (a * b) = η a + η b) ∧ (∃ b : ↥H, b • v = v ∧ η b ≠ 0) ∧
      ∀ w, cls H w ≠ cls H v → ∀ h : ↥H, h • w = w → η h = 0 := by
  obtain ⟨ρ, hρ, hρ'⟩ := T.exists_retraction H v
  have : Group.FG ↥H := (Group.fg_iff_subgroup_fg H).2 hfg
  have hsurj : Function.Surjective ρ := fun b => ⟨b, hρ b⟩
  have : Group.FG ↥(MulAction.stabilizer ↥H v) := Group.fg_of_surjective hsurj
  set B' := (MulAction.stabilizer ↥H v).map H.subtype
  have hB'fg : B'.FG := (Subgroup.fg_iff_submonoid_fg _).2
    (((Subgroup.fg_iff_submonoid_fg _).1 ((Group.fg_iff_subgroup_fg _).1 this)).map H.subtype)
  obtain ⟨ψ, hψ⟩ := (hloc v).exists_hom (B := B') (by rintro g ⟨b, hb, rfl⟩; exact hb) hB'fg
    fun h => hne <| by
      have : b₀ ∈ B' := ⟨⟨b₀, hb₀⟩, hfix, rfl⟩
      rwa [h, Subgroup.mem_bot] at this
  let e : ↥(MulAction.stabilizer ↥H v) →* ↥B' :=
    (Subgroup.equivMapOfInjective _ H.subtype H.subtype_injective).toMonoidHom
  refine ⟨fun h => ((ψ (e (ρ h))).toAdd : ℚ), fun a b => by simp, ?_, fun w hw h hh => by
    simp [hρ' w hw h hh]⟩
  by_contra! hall
  refine hψ (MonoidHom.ext fun x => ?_)
  obtain ⟨b, rfl⟩ := (Subgroup.equivMapOfInjective (MulAction.stabilizer ↥H v) H.subtype
    H.subtype_injective).surjective x
  have hz := hall b b.2
  rw [hρ] at hz
  exact toAdd_eq_zero.1 (by exact_mod_cast hz)

namespace Core

variable {T : FreeTree G E V} {H : Subgroup G} (C : Core T H)

/-- **The count.**  Edges and special vertices of a core are fewer than its vertices and any
family that detects the rational characters. -/
theorem card_le (hfg : H.FG) (hloc : ∀ v : V, IsLocallyIndicable ↥(MulAction.stabilizer G v))
    {ι : Type*} [Fintype ι] (s : ι → ↥H)
    (hs : ∀ θ : ↥H → ℚ, (∀ a b, θ (a * b) = θ a + θ b) → (∀ i, θ (s i) = 0) → θ = 0) :
    C.edges.card + C.special.card + 1 ≤ C.verts.card + Fintype.card ι := by
  classical
  obtain ⟨e₀, he₀⟩ := C.nonempty
  induction e₀ using Quotient.inductionOn' with | h e₀ => ?_
  set v₀ := T.ends e₀ true
  have hv₀ : cls H v₀ ∈ C.verts := C.ends_mem_verts he₀ true
  have hη : ∀ q : ↥C.special, ∃ η : ↥H → ℚ, (∀ a b, η (a * b) = η a + η b) ∧
      (∃ b : ↥H, b • q.1.out = q.1.out ∧ η b ≠ 0) ∧
      ∀ w, cls H w ≠ q.1 → ∀ h : ↥H, h • w = w → η h = 0 := fun q => by
    have hq : cls H q.1.out = q.1 := Quotient.out_eq q.1
    have hq' : cls H q.1.out ∈ C.special := by rw [hq]; exact q.2
    obtain ⟨-, b₀, hb₀, hfix, hne⟩ := C.mem_special.1 hq'
    obtain ⟨η, h₁, h₂, h₃⟩ := exists_character T hfg hloc hb₀ hfix hne
    exact ⟨η, h₁, h₂, fun w hw => h₃ w (hq.symm ▸ hw)⟩
  choose η hηadd hηne hηzero using hη
  -- The value of an edge function along a directed edge.
  let ext : (↥C.edges → ℚ) → E → ℚ :=
    fun c e => if h : cls H e ∈ C.edges then c ⟨_, h⟩ else 0
  let dartVal : E × Bool → (↥C.edges → ℚ) →ₗ[ℚ] ℚ := fun t =>
    if h : cls H t.1 ∈ C.edges then (if t.2 then (1 : ℚ) else -1) • LinearMap.proj ⟨_, h⟩ else 0
  have hdart : ∀ c t, dartVal t c = (if t.2 then 1 else -1) * ext c t.1 := fun c t => by
    by_cases h : cls H t.1 ∈ C.edges
    · obtain ⟨e, b⟩ := t
      cases b <;> simp [dartVal, ext, h]
    · simp [dartVal, ext, h]
  let Φ : ((↥C.edges → ℚ) × (↥C.special → ℚ)) →ₗ[ℚ] (ι → ℚ) :=
    LinearMap.pi fun i =>
      ((T.path v₀ ((s i : G) • v₀)).map dartVal).sum.comp (LinearMap.fst _ _ _) +
      ∑ q, η q (s i) • (LinearMap.proj q).comp (LinearMap.snd _ _ _)
  let δ : (↥C.verts → ℚ) →ₗ[ℚ] (↥C.edges → ℚ) := LinearMap.pi fun q =>
    LinearMap.proj ⟨T.endClass H q.1 true,
        mem_image.2 ⟨(q.1, true), by simp [q.2], rfl⟩⟩ -
      LinearMap.proj ⟨T.endClass H q.1 false,
        mem_image.2 ⟨(q.1, false), by simp [q.2], rfl⟩⟩
  have hker : ∀ x ∈ LinearMap.ker Φ, x.2 = 0 ∧ x.1 ∈ LinearMap.range δ := by
    rintro ⟨c, t⟩ hx
    obtain ⟨F, hF, -⟩ := T.exists_potential fun e => Multiplicative.ofAdd (ext c e)
    let f : V → ℚ := fun x => (F x).toAdd
    have hf : ∀ e, f (T.ends e true) = f (T.ends e false) + ext c e := fun e => by
      simp [f, hF e]
    have hwalk : ∀ x y (l : List (E × Bool)), IsEdgeWalk T.ends x l y →
        (l.map dartVal).sum c = f y - f x := by
      intro x y l hl
      induction l generalizing x with
      | nil => obtain rfl : x = y := hl; simp
      | cons u l ih =>
        rw [List.map_cons, List.sum_cons, LinearMap.add_apply, ih _ hl.2, hdart, ← hl.1]
        obtain ⟨e, b⟩ := u
        cases b <;> simp [hf e] <;> ring
    have hinv : ∀ (h : ↥H) e, ext c ((h : G) • e) = ext c e := fun h e => by
      simp only [ext, cls_smul h.2]
    have hD : ∀ (h : ↥H) x, f ((h : G) • x) - f x = f ((h : G) • v₀) - f v₀ := by
      intro h x
      obtain ⟨l, hl⟩ := T.connected x v₀
      induction l generalizing x with
      | nil => obtain rfl : x = v₀ := hl; rfl
      | cons u l ih =>
        rw [← ih _ hl.2, ← hl.1, ← T.ends_smul, ← T.ends_smul]
        obtain ⟨e, b⟩ := u
        cases b <;> simp [hf, hinv]
    let θ : ↥H → ℚ := fun h => f ((h : G) • v₀) - f v₀ + ∑ q, t q * η q h
    have hθ : θ = 0 := by
      refine hs θ (fun a b => ?_) fun i => ?_
      · have := hD a ((b : G) • v₀)
        simp only [θ, hηadd, mul_add, sum_add_distrib, Subgroup.coe_mul, mul_smul]
        linarith
      · have := congrFun (LinearMap.mem_ker.1 hx) i
        simp only [Φ, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.fst_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
          LinearMap.snd_apply, LinearMap.proj_apply, smul_eq_mul, Pi.zero_apply,
          hwalk _ _ _ (T.path_walk v₀ _)] at this
        simpa only [θ, mul_comm (t _)] using this
    have ht : t = 0 := by
      funext q
      obtain ⟨b, hfix, hb⟩ := hηne q
      have h₁ := congrFun hθ b
      have h₂ : f ((b : G) • v₀) - f v₀ = 0 := by
        rw [← hD b q.1.out, show (b : G) • q.1.out = q.1.out from hfix, sub_self]
      simp only [θ, h₂, zero_add, Pi.zero_apply] at h₁
      rw [sum_eq_single q (fun p _ hp => by
        rw [hηzero p q.1.out (by
          rw [show cls H q.1.out = q.1 from Quotient.out_eq q.1]
          exact fun e => hp (Subtype.ext e.symm)) b hfix, mul_zero]) (by simp)] at h₁
      exact (mul_eq_zero.1 h₁).resolve_right hb
    refine ⟨ht, (fun p => f p.1.out), ?_⟩
    have hinvf : ∀ (h : ↥H) x, f ((h : G) • x) = f x := fun h x => by
      have h₁ := congrFun hθ h
      simp only [θ, ht, Pi.zero_apply, zero_mul, sum_const_zero, add_zero] at h₁
      linarith [hD h x]
    funext ⟨q, hq⟩
    induction q using Quotient.inductionOn' with | h e => ?_
    have hout : ∀ x, f (cls H x).out = f x := fun x => by
      obtain ⟨h, hh, he⟩ := cls_eq_iff.1 (Quotient.out_eq (cls H x))
      rw [← he]
      exact hinvf ⟨h, hh⟩ x
    show f (cls H (T.ends e true)).out - f (cls H (T.ends e false)).out = _
    rw [hout, hout, hf e]
    simp [ext, show cls H e ∈ C.edges from hq]
  have h₁ := Φ.finrank_range_add_finrank_ker
  have h₂ : Module.finrank ℚ (LinearMap.range Φ) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℚ)
  have h₃ : Module.finrank ℚ (LinearMap.ker Φ) ≤ Module.finrank ℚ (LinearMap.range δ) :=
    LinearMap.finrank_le_finrank_of_injective
      (f := ((LinearMap.fst ℚ _ _).comp (LinearMap.ker Φ).subtype).codRestrict (LinearMap.range δ)
        fun x => (hker x x.2).2)
      fun x y hxy => Subtype.ext (Prod.ext (congrArg Subtype.val hxy)
        ((hker x x.2).1.trans (hker y y.2).1.symm))
  have h₄ := δ.finrank_range_add_finrank_ker
  have h₅ : 0 < Module.finrank ℚ (LinearMap.ker δ) := by
    refine Submodule.one_le_finrank_iff.2 fun h => ?_
    have hone : (fun _ => 1 : ↥C.verts → ℚ) ∈ LinearMap.ker δ :=
      LinearMap.mem_ker.2 (by ext q; simp [δ])
    rw [h, Submodule.mem_bot] at hone
    exact one_ne_zero (congrFun hone ⟨_, hv₀⟩)
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at h₁
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h₄
  omega

end Core

/-- **Cores through given vertices.** -/
theorem exists_core (T : FreeTree G E V) {H : Subgroup G} (hfg : H.FG) {v : V} {pts : Finset V}
    (hne : ∃ p ∈ pts, p ≠ v) :
    ∃ C : Core T H, cls H v ∈ C.verts ∧ ∀ p ∈ pts, cls H p ∈ C.verts := by
  classical
  obtain ⟨S, hS⟩ := hfg
  let pts' : Finset V := pts ∪ S.image (· • v)
  let edges : Finset (EdgeClass H E) :=
    pts'.biUnion fun p => ((T.path v p).map Prod.fst).toFinset.image (cls H)
  let R : V → Prop := fun x => ∀ e ∈ (T.path v x).map Prod.fst, cls H e ∈ edges
  have hpts : ∀ p ∈ pts', R p := fun p hp e he =>
    mem_biUnion.2 ⟨p, hp, mem_image_of_mem _ (List.mem_toFinset.2 he)⟩
  have hcomb : ∀ a ∈ H, ∀ x, R (a • v) → R x → R (a • x) := by
    intro a ha x hav hx e he
    rcases FreeTree.mem_path_or (y := a • v) he with h | h
    · exact hav e h
    · rw [show e = a • (a⁻¹ • e) from (smul_inv_smul a e).symm, FreeTree.mem_path_smul] at h
      rw [show e = a • (a⁻¹ • e) from (smul_inv_smul a e).symm, cls_smul ha]
      exact hx _ h
  have hH : ∀ h ∈ H, R (h • v) := fun h hh => by
    rw [← hS] at hh
    induction hh using Subgroup.closure_induction with
    | mem g hg => exact hpts _ (mem_union_right _ (mem_image_of_mem _ hg))
    | one => intro e he; simp [FreeTree.path_self] at he
    | mul a b ha _ iha ihb => rw [mul_smul]; exact hcomb a (hS ▸ ha) _ iha ihb
    | inv a ha iha =>
      intro e he
      rw [show e = a⁻¹ • (a • e) from (inv_smul_smul a e).symm,
        cls_smul (inv_mem (hS ▸ ha))]
      refine iha _ ?_
      rw [FreeTree.mem_path_comm]
      have := (FreeTree.mem_path_smul (T := T) (g := a) (x := v) (y := a⁻¹ • v) (e := e)).2 he
      rwa [smul_inv_smul] at this
  have hverts : ∀ x, cls H x ∈ T.classVerts H edges → R x := by
    intro x hx
    obtain ⟨e, b, he, hex⟩ := T.mem_classVerts.1 hx
    obtain ⟨p, hp, hep⟩ := mem_biUnion.1 he
    obtain ⟨e', he', hee⟩ := mem_image.1 hep
    obtain ⟨h, hh, rfl⟩ := cls_eq_iff.1 hee
    obtain ⟨k, hk, rfl⟩ := cls_eq_iff.1 hex.symm
    rw [show k • T.ends e b = (k * h⁻¹) • T.ends (h • e) b by
      rw [T.ends_smul, mul_smul, inv_smul_smul]]
    refine hcomb _ (mul_mem hk (inv_mem hh)) _ (hH _ (mul_mem hk (inv_mem hh))) ?_
    obtain ⟨⟨f, c⟩, hfc, hf⟩ := List.mem_map.1 (List.mem_toFinset.1 he')
    change f = h • e at hf
    subst hf
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hfc
    obtain ⟨z, hl₁, hl₂⟩ := IsEdgeWalk.append_iff.1 (hl ▸ T.path_walk v p)
    have hr := hl ▸ T.path_nodup v p
    by_cases hbc : b = c
    · subst hbc
      intro g hg
      have hw : T.path v (T.ends (h • e) b) = l₁ ++ [(h • e, b)] :=
        (FreeTree.eq_path (hl₁.append (m := [(h • e, b)]) ⟨hl₂.1, rfl⟩) (List.Pairwise.isChain (by
          rw [List.map_append, List.map_cons] at hr
          rw [List.map_append]
          exact hr.sublist (List.Sublist.append_left (by simp) _)))).symm
      refine hpts p hp g ?_
      rw [hw, List.map_append] at hg
      rw [hl, List.map_append, List.map_cons]
      simp only [List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hg ⊢
      exact hg.imp id Or.inl
    · obtain rfl : b = !c := by revert hbc; cases b <;> cases c <;> simp
      intro g hg
      have hw : T.path v (T.ends (h • e) (!c)) = l₁ := by
        refine (FreeTree.eq_path ?_ (List.Pairwise.isChain ?_)).symm
        · have := hl₂.1
          exact this.symm ▸ hl₁
        · rw [List.map_append] at hr
          exact hr.of_append_left
      refine hpts p hp g ?_
      rw [hw] at hg
      rw [hl, List.map_append]
      exact List.mem_append_left _ hg
  have hpath : ∀ p ∈ pts', p ≠ v → cls H p ∈ T.classVerts H edges ∧
      cls H v ∈ T.classVerts H edges ∧ edges.Nonempty := by
    intro p hp hpv
    have hne' := FreeTree.path_ne_nil (T := T) (Ne.symm hpv)
    obtain ⟨s, l, hl⟩ := List.exists_cons_of_ne_nil hne'
    obtain ⟨l', s', hl'⟩ : ∃ l' s', T.path v p = l' ++ [s'] :=
      ⟨_, _, (List.dropLast_concat_getLast hne').symm⟩
    have hs : cls H s.1 ∈ edges := hpts p hp _ (by simp [hl])
    have hs' : cls H s'.1 ∈ edges := hpts p hp _ (by simp [hl'])
    obtain ⟨z, -, hw₁, hw₂⟩ := IsEdgeWalk.append_iff.1 (hl' ▸ T.path_walk v p)
    refine ⟨T.mem_classVerts.2 ⟨s'.1, s'.2, hs', congrArg (cls H) hw₂⟩,
      T.mem_classVerts.2 ⟨s.1, !s.2, hs, congrArg (cls H) ?_⟩, ⟨_, hs⟩⟩
    exact (hl ▸ T.path_walk v p : IsEdgeWalk T.ends v (s :: l) p).1
  obtain ⟨p₀, hp₀, hp₀v⟩ := hne
  obtain ⟨-, hv, hedges⟩ := hpath p₀ (mem_union_left _ hp₀) hp₀v
  refine ⟨⟨edges, hedges, fun x y hx hy e he => ?_⟩, hv, fun p hp => ?_⟩
  · rcases FreeTree.mem_path_or (y := v) he with h | h
    · exact hverts x hx e (FreeTree.mem_path_comm.1 h)
    · exact hverts y hy e h
  · by_cases hpv : p = v
    · exact hpv.symm ▸ hv
    · exact (hpath p (mem_union_left _ hp) hpv).1

end TreeSpelling
