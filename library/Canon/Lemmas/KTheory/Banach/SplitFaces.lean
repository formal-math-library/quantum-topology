/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Functorial
import Canon.Lemmas.KTheory.Banach.SplitIdeal

/-!
# Split exactness for commuting idempotent endomorphisms

Let an algebra with an augmentation have commuting idempotent endomorphisms that keep the
augmentation.  In a subalgebra that they preserve, the classes killed by all of them come from the
elements on which all of them are scalar, and only one class of rank zero does so.

## Main results

* `KTheory.exists_map_faceKernel_eq`: the classes killed by all endomorphisms.
* `KTheory.eq_zero_of_map_faceKernel`: injectivity on classes of rank zero.
-/

noncomputable section

namespace KTheory

variable {G W : Type*} [Group G] [Ring W] [Algebra ℂ W] {σ : G →* (W →ₐ[ℂ] W)} {ε : W →ₐ[ℂ] ℂ}

/-- The action on an invariant subalgebra. -/
def subalgebraAction (σ : G →* (W →ₐ[ℂ] W)) (R : Subalgebra ℂ W)
    (hR : ∀ g, ∀ x ∈ R, σ g x ∈ R) : G →* (R →ₐ[ℂ] R) where
  toFun g := ((σ g).comp R.val).codRestrict R fun x => hR g x.1 x.2
  map_one' := AlgHom.ext fun x => Subtype.ext (DFunLike.congr_fun σ.map_one x.1)
  map_mul' g h := AlgHom.ext fun x => Subtype.ext (DFunLike.congr_fun (σ.map_mul g h) x.1)

/-- The subalgebra on which an endomorphism is scalar. -/
def scalarFace (e : W →ₐ[ℂ] W) : Subalgebra ℂ W :=
  (⊥ : Subalgebra ℂ W).comap e

/-- An element of `scalarFace` has a scalar value. -/
theorem mem_scalarFace {e : W →ₐ[ℂ] W} {x : W} :
    x ∈ scalarFace e ↔ ∃ c, e x = algebraMap ℂ W c := by
  simp [scalarFace, Algebra.mem_bot, eq_comm]

/-- The elements on which all endomorphisms of a list are scalar. -/
def faceKernel : List (W →ₐ[ℂ] W) → Subalgebra ℂ W
  | [] => ⊤
  | e :: l => scalarFace e ⊓ faceKernel l

/-- The elements of `faceKernel`. -/
theorem mem_faceKernel {l : List (W →ₐ[ℂ] W)} {x : W} :
    x ∈ faceKernel l ↔ ∀ e ∈ l, x ∈ scalarFace e := by
  induction l with
  | nil => simp [faceKernel]
  | cons e l ih => simp [faceKernel, ih]

/-- A **face map**: an equivariant idempotent endomorphism that keeps the augmentation. -/
structure IsFaceMap (σ : G →* (W →ₐ[ℂ] W)) (ε : W →ₐ[ℂ] ℂ) (e : W →ₐ[ℂ] W) : Prop where
  /-- It is equivariant. -/
  map_action : ∀ g x, e (σ g x) = σ g (e x)
  /-- It is idempotent. -/
  idem : ∀ x, e (e x) = e x
  /-- It keeps the augmentation. -/
  map_aug : ∀ x, ε (e x) = ε x

/-- The scalar value of a face map is the augmentation. -/
theorem IsFaceMap.eq_algebraMap_aug {e : W →ₐ[ℂ] W} (he : IsFaceMap σ ε e) {x : W}
    (hx : x ∈ scalarFace e) : e x = algebraMap ℂ W (ε x) := by
  obtain ⟨c, hc⟩ := mem_scalarFace.1 hx
  rw [hc, ← he.map_aug x, hc, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

/-- The scalar values of a face map are invariant. -/
theorem IsFaceMap.action_mem {e : W →ₐ[ℂ] W} (he : IsFaceMap σ ε e) (g : G) {x : W}
    (hx : x ∈ scalarFace e) : σ g x ∈ scalarFace e :=
  mem_scalarFace.2 ⟨ε x, by rw [he.map_action, he.eq_algebraMap_aug hx, AlgHom.commutes]⟩

variable [TopologicalSpace G]

section One

variable {R : Subalgebra ℂ W} {e : W →ₐ[ℂ] W}

/-- An endomorphism restricted to a subalgebra that it preserves. -/
def subalgebraEnd (e : W →ₐ[ℂ] W) (R : Subalgebra ℂ W) (hRe : ∀ x ∈ R, e x ∈ R) : R →ₐ[ℂ] R :=
  (e.comp R.val).codRestrict R fun x => hRe x.1 x.2

omit [TopologicalSpace G] in
/-- The restricted endomorphism is equivariant. -/
theorem subalgebraEnd_action (hR : ∀ g, ∀ x ∈ R, σ g x ∈ R) (hRe : ∀ x ∈ R, e x ∈ R)
    (he : IsFaceMap σ ε e) (g : G) (x : R) :
    subalgebraEnd e R hRe (subalgebraAction σ R hR g x) =
      subalgebraAction σ R hR g (subalgebraEnd e R hRe x) :=
  Subtype.ext (he.map_action g x.1)

omit [TopologicalSpace G] in
/-- The augmentation of a subalgebra is invariant. -/
theorem aug_val_action (hR : ∀ g, ∀ x ∈ R, σ g x ∈ R)
    (hε : ∀ g x, ε (σ g x) = ε x) (g : G) (x : R) :
    ε.comp R.val (subalgebraAction σ R hR g x) =
      (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (ε.comp R.val x) :=
  hε g x.1

omit [TopologicalSpace G] in
/-- The scalar values inside an invariant subalgebra are invariant. -/
theorem inf_scalarFace_mem (hR : ∀ g, ∀ x ∈ R, σ g x ∈ R)
    (he : IsFaceMap σ ε e) :
    ∀ g, ∀ x ∈ R ⊓ scalarFace e, σ g x ∈ R ⊓ scalarFace e :=
  fun g x hx => ⟨hR g x hx.1, he.action_mem g hx.2⟩

omit [TopologicalSpace G] in
/-- An inclusion of invariant subalgebras is equivariant. -/
theorem inclusion_action (hR : ∀ g, ∀ x ∈ R, σ g x ∈ R)
    {S : Subalgebra ℂ W} (hS : ∀ g, ∀ x ∈ S, σ g x ∈ S) (h : R ≤ S) (g : G)
    (x : R) : Subalgebra.inclusion h (subalgebraAction σ R hR g x) =
      subalgebraAction σ S hS g (Subalgebra.inclusion h x) :=
  rfl

/-- Two opposite inclusions of invariant subalgebras give inverse maps of classes. -/
theorem map_inclusion_inclusion (hR : ∀ g, ∀ x ∈ R, σ g x ∈ R) {S : Subalgebra ℂ W}
    (hS : ∀ g, ∀ x ∈ S, σ g x ∈ S) (h : R ≤ S) (h' : S ≤ R)
    (z : equivariantK0 (subalgebraAction σ R hR)) :
    equivariantK0.map _ (inclusion_action hS hR h')
      (equivariantK0.map _ (inclusion_action hR hS h) z) = z :=
  (k0_map_map_eq (Subalgebra.inclusion h) (inclusion_action hR hS h) (Subalgebra.inclusion h')
    (inclusion_action hS hR h') (AlgHom.id ℂ R) (fun _ _ => rfl) (fun _ => rfl) z).trans
    (k0_map_id _ z)

omit [TopologicalSpace G] in
/-- An inclusion commutes with an endomorphism that preserves both subalgebras. -/
theorem subalgebraEnd_inclusion {S : Subalgebra ℂ W} (hSe : ∀ x ∈ S, e x ∈ S)
    (hRe : ∀ x ∈ R, e x ∈ R) (h : R ≤ S) (x : R) :
    subalgebraEnd e S hSe (Subalgebra.inclusion h x) =
      Subalgebra.inclusion h (subalgebraEnd e R hRe x) :=
  rfl

omit [TopologicalSpace G] in
/-- A face map splits an invariant subalgebra. -/
theorem isSplitPair_faceMap (hR : ∀ g, ∀ x ∈ R, σ g x ∈ R)
    (hRe : ∀ x ∈ R, e x ∈ R)
    (he : IsFaceMap σ ε e) (hε : ∀ g x, ε (σ g x) = ε x)
    (hS : ∀ g, ∀ x ∈ (subalgebraEnd e R hRe).range,
      subalgebraAction σ R hR g x ∈ (subalgebraEnd e R hRe).range) :
    IsSplitPair (subalgebraAction σ R hR)
      (subalgebraAction (subalgebraAction σ R hR) (subalgebraEnd e R hRe).range hS)
      (1 : G →* (ℂ →ₐ[ℂ] ℂ))
      (subalgebraAction σ (R ⊓ scalarFace e) (inf_scalarFace_mem hR he))
      (subalgebraEnd e R hRe).rangeRestrict (ε.comp R.val)
      (subalgebraEnd e R hRe).range.val (Algebra.ofId ℂ R)
      (Subalgebra.inclusion inf_le_left) ((ε.comp R.val).comp (subalgebraEnd e R hRe).range.val)
      (AlgHom.id ℂ ℂ) (ε.comp (R ⊓ scalarFace e).val) where
  map_left g r := Subtype.ext (subalgebraEnd_action hR hRe he g r)
  map_right := aug_val_action hR hε
  map_secLeft _ _ := rfl
  map_secRight g c := ((subalgebraAction σ R hR g).commutes c).symm
  map_incl _ _ := rfl
  map_aug := aug_val_action _ hε
  left_secLeft := fun ⟨_, y, hy⟩ => Subtype.ext (Subtype.ext (by
    subst hy
    exact he.idem y.1))
  right_secRight c := (ε.comp R.val).commutes c
  left_secRight c := (subalgebraEnd e R hRe).rangeRestrict.commutes c
  aug_comm r := he.map_aug r.1
  left_incl x := Subtype.ext (Subtype.ext (he.eq_algebraMap_aug x.2.2))
  right_incl _ := rfl
  injective := Subalgebra.inclusion_injective _
  exists_incl_eq r c hp _ := ⟨⟨r.1, r.2, mem_scalarFace.2
    ⟨c, congrArg (fun u : (subalgebraEnd e R hRe).range => (u.1 : W)) hp⟩⟩, rfl⟩

omit [TopologicalSpace G] in
/-- The range of the restricted face map is invariant. -/
theorem range_subalgebraEnd_mem (hR : ∀ g, ∀ x ∈ R, σ g x ∈ R)
    (hRe : ∀ x ∈ R, e x ∈ R)
    (he : IsFaceMap σ ε e) :
    ∀ g, ∀ x ∈ (subalgebraEnd e R hRe).range,
      subalgebraAction σ R hR g x ∈ (subalgebraEnd e R hRe).range := by
  rintro g _ ⟨y, rfl⟩
  exact ⟨subalgebraAction σ R hR g y, subalgebraEnd_action hR hRe he g y⟩

/-- The classes killed by one face map come from its scalar values. -/
theorem exists_map_scalarFace_eq (hR : ∀ g, ∀ x ∈ R, σ g x ∈ R)
    (hRe : ∀ x ∈ R, e x ∈ R)
    (he : IsFaceMap σ ε e) (hε : ∀ g x, ε (σ g x) = ε x)
    {y : equivariantK0 (subalgebraAction σ R hR)}
    (hy : equivariantK0.map _ (subalgebraEnd_action hR hRe he) y = 0) :
    ∃ z : equivariantK0 (subalgebraAction σ (R ⊓ scalarFace e) (inf_scalarFace_mem hR he)),
      equivariantK0.map _ (aug_val_action (inf_scalarFace_mem hR he) hε) z = 0 ∧
      equivariantK0.map _ (inclusion_action (inf_scalarFace_mem hR he) hR inf_le_left) z = y := by
  have h := isSplitPair_faceMap hR hRe he hε (range_subalgebraEnd_mem hR hRe he)
  have hp : ∀ r, (subalgebraEnd e R hRe).rangeRestrict (subalgebraEnd e R hRe r) =
      (subalgebraEnd e R hRe).rangeRestrict r := fun r => Subtype.ext (Subtype.ext (he.idem r.1))
  have h₁ := congrArg (equivariantK0.map _ h.map_left) hy
  rw [k0_map_map_eq _ (subalgebraEnd_action hR hRe he) _ h.map_left _ h.map_left hp, map_zero] at h₁
  have h₂ := congrArg (equivariantK0.map _ h.map_right) hy
  rw [k0_map_map_eq _ (subalgebraEnd_action hR hRe he) _ h.map_right _ h.map_right
    (fun r => he.map_aug r.1), map_zero] at h₂
  exact h.exists_map_eq h₁ h₂

/-- Classes of rank zero of the scalar values of a face map map injectively. -/
theorem eq_zero_of_map_scalarFace (hR : ∀ g, ∀ x ∈ R, σ g x ∈ R)
    (hRe : ∀ x ∈ R, e x ∈ R) (he : IsFaceMap σ ε e)
    (hε : ∀ g x, ε (σ g x) = ε x)
    {z : equivariantK0 (subalgebraAction σ (R ⊓ scalarFace e) (inf_scalarFace_mem hR he))}
    (hz : equivariantK0.map _ (aug_val_action (inf_scalarFace_mem hR he) hε) z = 0)
    (hi : equivariantK0.map _
      (inclusion_action (inf_scalarFace_mem hR he) hR inf_le_left) z = 0) : z = 0 :=
  (isSplitPair_faceMap hR hRe he hε (range_subalgebraEnd_mem hR hRe he)).eq_zero_of_map_eq_zero
    hz hi

end One

section List

variable {l : List (W →ₐ[ℂ] W)}

omit [TopologicalSpace G] in
/-- The common scalar values inside an invariant subalgebra are invariant. -/
theorem inf_faceKernel_mem {R : Subalgebra ℂ W} (hR : ∀ g, ∀ x ∈ R, σ g x ∈ R)
    (hl : ∀ e ∈ l, IsFaceMap σ ε e) :
    ∀ g, ∀ x ∈ R ⊓ faceKernel l, σ g x ∈ R ⊓ faceKernel l :=
  fun g x hx => ⟨hR g x hx.1, mem_faceKernel.2 fun e he =>
    (hl e he).action_mem g (mem_faceKernel.1 hx.2 e he)⟩

omit [TopologicalSpace G] in
/-- Commuting face maps preserve the scalar values of one another. -/
theorem IsFaceMap.map_mem_inf {e e' : W →ₐ[ℂ] W} (he : IsFaceMap σ ε e)
    (hcomm : ∀ x, e (e' x) = e' (e x)) {R : Subalgebra ℂ W} (hR : ∀ x ∈ R, e' x ∈ R) {x : W}
    (hx : x ∈ R ⊓ scalarFace e) : e' x ∈ R ⊓ scalarFace e :=
  ⟨hR x hx.1, mem_scalarFace.2 ⟨ε x, by rw [hcomm, he.eq_algebraMap_aug hx.2, AlgHom.commutes]⟩⟩

/-- **Classes of rank zero killed by commuting face maps come from their common scalar
values.** -/
theorem exists_map_faceKernel_eq (hε : ∀ g x, ε (σ g x) = ε x)
    (hl : ∀ e ∈ l, IsFaceMap σ ε e) (hcomm : ∀ e ∈ l, ∀ e' ∈ l, ∀ x, e (e' x) = e' (e x))
    {R : Subalgebra ℂ W} (hR : ∀ g, ∀ x ∈ R, σ g x ∈ R) (hRe : ∀ e ∈ l, ∀ x ∈ R, e x ∈ R)
    {y : equivariantK0 (subalgebraAction σ R hR)}
    (hy₀ : equivariantK0.map _ (aug_val_action hR hε) y = 0)
    (hy : ∀ e (he : e ∈ l),
      equivariantK0.map _ (subalgebraEnd_action hR (hRe e he) (hl e he)) y = 0) :
    ∃ z : equivariantK0 (subalgebraAction σ (R ⊓ faceKernel l) (inf_faceKernel_mem hR hl)),
      equivariantK0.map _ (aug_val_action (inf_faceKernel_mem hR hl) hε) z = 0 ∧
      equivariantK0.map _ (inclusion_action (inf_faceKernel_mem hR hl) hR inf_le_left) z = y := by
  induction l generalizing R with
  | nil =>
    have h : R ≤ R ⊓ faceKernel [] := le_inf le_rfl le_top
    refine ⟨equivariantK0.map _ (inclusion_action hR (inf_faceKernel_mem hR hl) h) y, ?_, ?_⟩
    · rw [k0_map_map_eq _ _ _ _ _ (aug_val_action hR hε) fun _ => rfl, hy₀]
    · exact map_inclusion_inclusion hR (inf_faceKernel_mem hR hl) h inf_le_left y
  | cons e l ih =>
    have hle := hl e List.mem_cons_self
    obtain ⟨z₁, hz₁, hzy⟩ := exists_map_scalarFace_eq hR (hRe e List.mem_cons_self) hle hε
      (hy e List.mem_cons_self)
    have hR' := inf_scalarFace_mem hR hle
    have hRe' : ∀ e' ∈ l, ∀ x ∈ R ⊓ scalarFace e, e' x ∈ R ⊓ scalarFace e := fun e' he' x hx =>
      hle.map_mem_inf (hcomm e List.mem_cons_self e' (List.mem_cons_of_mem _ he'))
        (hRe e' (List.mem_cons_of_mem _ he')) hx
    obtain ⟨z, hz, hzz⟩ := ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
      (fun a ha b hb => hcomm a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      hR' hRe' hz₁ fun e' he' => by
        refine eq_zero_of_map_scalarFace hR (hRe e List.mem_cons_self) hle hε ?_ ?_
        · rw [k0_map_map_eq _ _ _ _ _ (aug_val_action hR' hε)
            fun x => (hl e' (List.mem_cons_of_mem _ he')).map_aug x.1, hz₁]
        · have hm := List.mem_cons_of_mem e he'
          have hk : ∀ g (x : ↥(R ⊓ scalarFace e)),
              (subalgebraEnd e' R (hRe e' hm)).comp (Subalgebra.inclusion inf_le_left)
                  (subalgebraAction σ _ hR' g x) =
                subalgebraAction σ R hR g ((subalgebraEnd e' R (hRe e' hm)).comp
                  (Subalgebra.inclusion inf_le_left) x) :=
            fun g x => Subtype.ext ((hl e' hm).map_action g x.1)
          rw [k0_map_map_eq _ _ _ _ _ hk fun x =>
              (subalgebraEnd_inclusion (hRe e' hm) (hRe' e' he') inf_le_left x).symm,
            ← k0_map_map_eq _ (inclusion_action hR' hR inf_le_left) _
              (subalgebraEnd_action hR (hRe e' hm) (hl e' hm)) _ hk (fun _ => rfl), hzy,
            hy e' hm]
    have h : R ⊓ scalarFace e ⊓ faceKernel l ≤ R ⊓ faceKernel (e :: l) := (inf_assoc _ _ _).le
    refine ⟨equivariantK0.map _ (inclusion_action _ (inf_faceKernel_mem hR hl) h) z, ?_, ?_⟩
    · rw [k0_map_map_eq _ _ _ _ _ (aug_val_action _ hε) fun _ => rfl, hz]
    · rw [← hzy, ← hzz, k0_map_map _ _ _ _ fun g r => rfl, k0_map_map _ _ _ _ fun g r => rfl]
      rfl

/-- **Classes of rank zero of the common scalar values of commuting face maps map
injectively.** -/
theorem eq_zero_of_map_faceKernel (hε : ∀ g x, ε (σ g x) = ε x)
    (hl : ∀ e ∈ l, IsFaceMap σ ε e) (hcomm : ∀ e ∈ l, ∀ e' ∈ l, ∀ x, e (e' x) = e' (e x))
    {R : Subalgebra ℂ W} (hR : ∀ g, ∀ x ∈ R, σ g x ∈ R) (hRe : ∀ e ∈ l, ∀ x ∈ R, e x ∈ R)
    {z : equivariantK0 (subalgebraAction σ (R ⊓ faceKernel l) (inf_faceKernel_mem hR hl))}
    (hz : equivariantK0.map _ (aug_val_action (inf_faceKernel_mem hR hl) hε) z = 0)
    (hi : equivariantK0.map _
      (inclusion_action (inf_faceKernel_mem hR hl) hR inf_le_left) z = 0) : z = 0 := by
  induction l generalizing R with
  | nil =>
    have h : R ≤ R ⊓ faceKernel [] := le_inf le_rfl le_top
    have h' := congrArg (equivariantK0.map _
      (inclusion_action hR (inf_faceKernel_mem hR hl) h)) hi
    rwa [map_inclusion_inclusion (inf_faceKernel_mem hR hl) hR inf_le_left h z, map_zero] at h'
  | cons e l ih =>
    have hle := hl e List.mem_cons_self
    have hR' := inf_scalarFace_mem hR hle
    have hl' : ∀ e' ∈ l, IsFaceMap σ ε e' := fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    have hRe' : ∀ e' ∈ l, ∀ x ∈ R ⊓ scalarFace e, e' x ∈ R ⊓ scalarFace e := fun e' he' x hx =>
      hle.map_mem_inf (hcomm e List.mem_cons_self e' (List.mem_cons_of_mem _ he'))
        (hRe e' (List.mem_cons_of_mem _ he')) hx
    have h : R ⊓ faceKernel (e :: l) ≤ R ⊓ scalarFace e ⊓ faceKernel l := (inf_assoc _ _ _).ge
    have h' : R ⊓ scalarFace e ⊓ faceKernel l ≤ R ⊓ faceKernel (e :: l) := (inf_assoc _ _ _).le
    have e₀ : equivariantK0.map _ (inclusion_action _ (inf_faceKernel_mem hR' hl') h) z = 0 := by
      refine ih hl' (fun a ha b hb => hcomm a (List.mem_cons_of_mem _ ha) b
        (List.mem_cons_of_mem _ hb)) hR' hRe' ?_ ?_
      · rw [k0_map_map_eq _ _ _ _ _ (aug_val_action _ hε) fun _ => rfl, hz]
      · refine eq_zero_of_map_scalarFace hR (hRe e List.mem_cons_self) hle hε ?_ ?_
        · rw [k0_map_map_eq _ _ _ _ _ (aug_val_action (inf_faceKernel_mem hR' hl') hε) fun _ => rfl,
            k0_map_map_eq _ _ _ _ _ (aug_val_action (inf_faceKernel_mem hR hl) hε) fun _ => rfl, hz]
        · rw [k0_map_map_eq _ _ _ _ _ (inclusion_action (inf_faceKernel_mem hR' hl') hR
              (inf_le_left.trans inf_le_left)) fun _ => rfl,
            k0_map_map_eq _ _ _ _ _ (inclusion_action (inf_faceKernel_mem hR hl) hR inf_le_left)
              fun _ => rfl, hi]
    have e₁ := congrArg (equivariantK0.map _
      (inclusion_action (inf_faceKernel_mem hR' hl') (inf_faceKernel_mem hR hl) h')) e₀
    rwa [map_inclusion_inclusion (inf_faceKernel_mem hR hl) (inf_faceKernel_mem hR' hl') h h' z,
      map_zero] at e₁

end List

end KTheory
