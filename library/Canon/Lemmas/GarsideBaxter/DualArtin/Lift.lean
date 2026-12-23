import Canon.GarsideBaxter.DualArtin
import Canon.Lemmas.GarsideBaxter.DualArtin.LiftProd
import Canon.Lemmas.GarsideBaxter.Polyhedron.FlagPieces
import Canon.Lemmas.GarsideBaxter.Polyhedron.GroupPotential
import Canon.Lemmas.GarsideBaxter.Polyhedron.IntervalFlag

/-!
# The interval inside the dual Artin group

The interval `[1, w]` lifts to the dual Artin group: an element goes to the product of a shortest
word of reflections. A graded map of the interval into a group `G` extends to a homomorphism of
the dual Artin group. If the flag complex of the image is finitely null, this homomorphism is
bijective: it is surjective as the complex is connected, and it is injective as the lifts form a
cocycle on the complex, which has a potential.

* `GarsideBaxter.dualLift`: the lift of the interval.
* `GarsideBaxter.isGradedMap_dualLift`: it is graded.
* `GarsideBaxter.dualHom`: the extension of a graded map.
* `GarsideBaxter.dualHom_bijective`: the bijectivity.
* `GarsideBaxter.isFinitelyNull_flag_dualLift`: the flag complex of the lift is finitely null.
-/

open Set GarsideBaxter.Polyhedron

namespace GarsideBaxter

variable {B W G : Type*} [Group W] [Group G] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {w : W}

variable (cs) in
/-- A map of the reflections that agrees on shortest words respects the relators. -/
theorem lift_dualArtinRelators {f : IntervalReflection cs w → G}
    (hf : ∀ l l' : List (IntervalReflection cs w),
      intervalWordProd cs l = intervalWordProd cs l' →
      intervalWordProd cs l ∈ reflectionInterval cs w →
      reflectionLength cs (intervalWordProd cs l) = l.length → l'.length = l.length →
      (l.map f).prod = (l'.map f).prod) :
    ∀ x ∈ dualArtinRelators cs w, FreeGroup.lift f x = 1 := by
  rintro x ⟨l, l', h₁, h₂, h₃, h₄, rfl⟩
  rw [map_mul, map_inv, map_list_prod, map_list_prod, List.map_map, List.map_map, mul_inv_eq_one]
  simpa [Function.comp_def] using hf l l' h₁ h₂ h₃ h₄

variable (cs w) in
/-- The projection of the dual Artin group onto the Coxeter group. -/
def dualProj : DualArtinGroup cs w →* W :=
  PresentedGroup.toGroup (f := Subtype.val) (lift_dualArtinRelators cs fun _ _ h _ _ _ => h)

/-- The projection sends a generator to its reflection. -/
@[simp]
theorem dualProj_of (r : IntervalReflection cs w) : dualProj cs w (.of cs w r) = r :=
  PresentedGroup.toGroup.of _

variable (cs w) in
/-- The degree of the dual Artin group, one on each generator. -/
def dualDegree : DualArtinGroup cs w →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd 1)
    (lift_dualArtinRelators cs fun _ _ _ _ _ h => by simp [h])

/-- A generator has degree one. -/
@[simp]
theorem dualDegree_of (r : IntervalReflection cs w) :
    dualDegree cs w (.of cs w r) = Multiplicative.ofAdd 1 :=
  PresentedGroup.toGroup.of _

/-- An element of the interval is the value of a shortest word of reflections of the interval. -/
theorem exists_intervalWord {u : W} (hu : u ∈ reflectionInterval cs w) :
    ∃ l : List (IntervalReflection cs w),
      intervalWordProd cs l = u ∧ l.length = reflectionLength cs u := by
  obtain ⟨l, hlen, hrefl, rfl⟩ := exists_minimal_reflection_word cs u
  have hmem : ∀ t ∈ l, t ∈ reflectionInterval cs w := by
    intro t ht
    obtain ⟨a, b, rfl⟩ := List.append_of_mem ht
    have e : (a ++ t :: b).prod = a.prod * t * b.prod := by simp [mul_assoc]
    refine mem_reflectionInterval_of_mul cs (a := a.prod) (c := b.prod) (e ▸ hu) ?_
    have h₁ := reflectionLength_prod_le cs fun r hr => hrefl r (List.mem_append_left _ hr)
    have h₂ := reflectionLength_prod_le cs (l := [t]) fun r hr =>
      hrefl r (by simp [List.mem_singleton.1 hr])
    have h₃ := reflectionLength_prod_le cs (l := b) fun r hr =>
      hrefl r (by simp [hr])
    rw [← e, ← hlen]
    simp only [List.length_append, List.length_cons, List.prod_singleton, List.length_nil] at *
    omega
  refine ⟨l.attach.map fun t => ⟨t.1, hrefl _ t.2, hmem _ t.2⟩, ?_, by simpa using hlen⟩
  simp [intervalWordProd, Function.comp_def]

variable (cs w) in
open scoped Classical in
/-- The lift of the interval to the dual Artin group: the product of a shortest word. -/
noncomputable def dualLift (u : W) : DualArtinGroup cs w :=
  if h : u ∈ reflectionInterval cs w then
    ((exists_intervalWord h).choose.map (DualArtinGroup.of cs w)).prod
  else 1

/-- The lift of the value of a shortest word is the product of its letters. -/
theorem dualLift_intervalWordProd {l : List (IntervalReflection cs w)}
    (hmem : intervalWordProd cs l ∈ reflectionInterval cs w)
    (hlen : l.length = reflectionLength cs (intervalWordProd cs l)) :
    dualLift cs w (intervalWordProd cs l) = (l.map (DualArtinGroup.of cs w)).prod := by
  rw [dualLift, dif_pos hmem]
  have h := (exists_intervalWord hmem).choose_spec
  exact (DualArtinGroup.prod_of_eq cs h.1.symm hmem hlen.symm (h.2.trans hlen.symm)).symm

/-- The lift is a section of the projection. -/
theorem dualProj_dualLift {u : W} (hu : u ∈ reflectionInterval cs w) :
    dualProj cs w (dualLift cs w u) = u := by
  obtain ⟨l, rfl, hlen⟩ := exists_intervalWord hu
  rw [dualLift_intervalWordProd hu hlen, map_list_prod, List.map_map]
  simp [intervalWordProd, Function.comp_def]

variable (cs w) in
/-- The lift of the interval is graded. -/
theorem isGradedMap_dualLift :
    IsGradedMap cs w (dualLift cs w) fun g => (dualDegree cs w g).toAdd where
  map_mul a ha b hb hab hlen := by
    obtain ⟨la, rfl, hla⟩ := exists_intervalWord ha
    obtain ⟨lb, rfl, hlb⟩ := exists_intervalWord hb
    have e : intervalWordProd cs la * intervalWordProd cs lb = intervalWordProd cs (la ++ lb) := by
      simp [intervalWordProd]
    rw [e] at hab hlen
    rw [e, dualLift_intervalWordProd hab (by rw [hlen, List.length_append, hla, hlb]),
      dualLift_intervalWordProd ha hla, dualLift_intervalWordProd hb hlb, List.map_append,
      List.prod_append]
  injOn a ha b hb h := by
    rw [← dualProj_dualLift ha, h, dualProj_dualLift hb]
  deg_mul g h := by simp
  deg_map a ha := by
    obtain ⟨l, rfl, hlen⟩ := exists_intervalWord ha
    rw [dualLift_intervalWordProd ha hlen, map_list_prod, List.map_map, ← hlen]
    simp [Function.comp_def]

/-- A generator is the lift of its reflection. -/
theorem dualLift_of (r : IntervalReflection cs w) :
    dualLift cs w r.1 = .of cs w r := by
  have hr : reflectionLength cs r.1 = 1 :=
    le_antisymm (by simpa using reflectionLength_prod_le cs (l := [r.1]) (by simpa using r.2.1))
      (Nat.one_le_iff_ne_zero.2 fun h0 => Nat.not_odd_zero
        (cs.length_one ▸ eq_one_of_reflectionLength_eq_zero cs h0 ▸ r.2.1.odd_length))
  simpa [intervalWordProd] using dualLift_intervalWordProd (l := [r])
    (by simpa [intervalWordProd] using r.2.2) (by simpa [intervalWordProd] using hr.symm)

variable {φ : W → G} {deg : G → ℤ}

/-- The homomorphism of the dual Artin group extending a graded map. -/
noncomputable def dualHom (hφ : IsGradedMap cs w φ deg) : DualArtinGroup cs w →* G :=
  dualArtinLift hφ.map_mul

/-- The extension sends a generator to the value of its reflection. -/
@[simp]
theorem dualHom_of (hφ : IsGradedMap cs w φ deg) (r : IntervalReflection cs w) :
    dualHom hφ (.of cs w r) = φ r :=
  dualArtinLift_of _ r

/-- The extension restricts to the graded map on the interval. -/
theorem dualHom_dualLift (hφ : IsGradedMap cs w φ deg) {u : W}
    (hu : u ∈ reflectionInterval cs w) : dualHom hφ (dualLift cs w u) = φ u :=
  dualArtinLift_apply _ (isGradedMap_dualLift cs w).map_mul dualLift_of hu

/-- The quotients of lifts form a cocycle on the flag complex of the image. -/
theorem exists_isCocycle_dualLift (hφ : IsGradedMap cs w φ deg)
    (hprod : ∀ a ∈ reflectionInterval cs w, ∀ b ∈ reflectionInterval cs w,
      ∀ c ∈ reflectionInterval cs w, φ a * φ b = φ c → a * b = c) :
    ∃ c : G → G → DualArtinGroup cs w, IsCocycle (flag (φ '' reflectionInterval cs w)) c ∧
      ∀ g, ∀ b ∈ reflectionInterval cs w, c g (g * φ b) = dualLift cs w b := by
  classical
  let ψ : G → DualArtinGroup cs w := fun y =>
    dualLift cs w (Function.invFunOn φ (reflectionInterval cs w) y)
  have hψ : ∀ b ∈ reflectionInterval cs w, ψ (φ b) = dualLift cs w b := fun b hb =>
    congrArg (dualLift cs w) (hφ.injOn.leftInvOn_invFunOn hb)
  refine ⟨fun u v => if u⁻¹ * v ∈ φ '' reflectionInterval cs w then ψ (u⁻¹ * v)
    else (ψ (v⁻¹ * u))⁻¹, fun σ hσ => ?_, fun g b hb => ?_⟩
  · obtain ⟨g, d, x, hx, hrange⟩ := hφ.exists_chain hprod σ hσ
    let v : Fin (d + 1) → G := fun j => g * φ (Fin.partialProd x j)
    let f : Fin (d + 1) → DualArtinGroup cs w := fun j => dualLift cs w (Fin.partialProd x j)
    have hquot : ∀ a b, a ≤ b → (v a)⁻¹ * v b = φ (blockProd x a b) := fun a b hab => by
      rw [← hφ.inv_mul_partialProd hx hab]
      simp [v, mul_assoc]
    have hval : ∀ a b, a ≤ b → ψ ((v a)⁻¹ * v b) = (f a)⁻¹ * f b := fun a b hab => by
      rw [hquot a b hab, hψ _ (hx.blockProd_mem cs hab),
        (isGradedMap_dualLift cs w).inv_mul_partialProd hx hab]
    have key : ∀ a b, (if (v a)⁻¹ * v b ∈ φ '' reflectionInterval cs w then ψ ((v a)⁻¹ * v b)
        else (ψ ((v b)⁻¹ * v a))⁻¹) = (f a)⁻¹ * f b := by
      intro a b
      rcases le_or_gt a b with hab | hba
      · rw [if_pos ⟨_, hx.blockProd_mem cs hab, (hquot a b hab).symm⟩, hval a b hab]
      · rw [if_neg, hval b a hba.le, mul_inv_rev, inv_inv]
        rintro ⟨e, he, hev⟩
        have hdeg : deg (v b) = deg (v a) + reflectionLength cs e := by
          rw [← hφ.deg_map e he, ← hφ.deg_mul, hev, mul_inv_cancel_left]
        have : deg (v b) < deg (v a) := hφ.strictMono_deg hx g hba
        omega
    intro u hu v' hv w' hw
    obtain ⟨a, rfl⟩ : u ∈ range v := hrange ▸ hu
    obtain ⟨b, rfl⟩ : v' ∈ range v := hrange ▸ hv
    obtain ⟨e, rfl⟩ : w' ∈ range v := hrange ▸ hw
    simp only [key]
    group
  · simp only [inv_mul_cancel_left, if_pos (mem_image_of_mem φ hb), hψ b hb]

variable (hφ : IsGradedMap cs w φ deg)
  (hprod : ∀ a ∈ reflectionInterval cs w, ∀ b ∈ reflectionInterval cs w,
    ∀ c ∈ reflectionInterval cs w, φ a * φ b = φ c → a * b = c)
  (hnull : IsFinitelyNull (flag (φ '' reflectionInterval cs w)))

include hprod hnull in
/-- **The dual Artin group maps bijectively onto a group with a finitely null flag complex.** -/
theorem dualHom_bijective : Function.Bijective (dualHom hφ) := by
  have h1 : (1 : G) ∈ φ '' reflectionInterval cs w :=
    ⟨1, one_mem_reflectionInterval cs w, hφ.map_one⟩
  have hedge : ∀ g, ∀ b ∈ reflectionInterval cs w,
      ∃ σ ∈ (flag (φ '' reflectionInterval cs w)).faces, g ∈ σ ∧ g * φ b ∈ σ := fun g b hb => by
    classical
    refine ⟨{g, g * φ b}, ⟨Finset.insert_nonempty _ _, ?_⟩, by simp, by simp⟩
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [h1, mem_image_of_mem φ hb]
  obtain ⟨c, hc, hcg⟩ := exists_isCocycle_dualLift hφ hprod
  obtain ⟨Φ, hΦ⟩ := hnull.exists_groupPotential hc
  refine ⟨(injective_iff_map_eq_one _).2 fun d hd => ?_, fun g => ?_⟩
  · have hstep : ∀ (r : IntervalReflection cs w) g,
        Φ (g * dualHom hφ (.of cs w r)) = Φ g * .of cs w r := by
      intro r g
      obtain ⟨σ, hσ, hg, hg'⟩ := hedge g r.1 r.2.2
      rw [dualHom_of, ← inv_mul_eq_iff_eq_mul, hΦ σ hσ _ hg _ hg', hcg g r.1 r.2.2, dualLift_of]
    have key : ∀ d, ∀ g, Φ (g * dualHom hφ d) = Φ g * d := by
      intro d
      have hgen : Subgroup.closure (range (DualArtinGroup.of cs w)) = ⊤ :=
        PresentedGroup.closure_range_of _
      induction (hgen ▸ Subgroup.mem_top d :
        d ∈ Subgroup.closure (range (DualArtinGroup.of cs w))) using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨r, rfl⟩ := hx
        exact hstep r
      | one => simp
      | mul x y _ _ hx hy => intro g; rw [map_mul, ← mul_assoc, hy, hx, mul_assoc]
      | inv x _ hx => intro g; rw [eq_mul_inv_iff_mul_eq, ← hx, map_inv, inv_mul_cancel_right]
    simpa [hd] using (key d 1).symm
  · have hreach := hnull.reach (singleton_mem_flag h1 1) (singleton_mem_flag h1 g)
    induction hreach with
    | refl => exact ⟨1, map_one _⟩
    | @tail a b _ h ih =>
      obtain ⟨σ, hσ, ha, hb⟩ := h
      obtain ⟨d, rfl⟩ := ih
      rcases hσ.2 _ ha _ hb with ⟨e, he, hev⟩ | ⟨e, he, hev⟩
      · exact ⟨d * dualLift cs w e, by rw [map_mul, dualHom_dualLift hφ he, hev,
          mul_inv_cancel_left]⟩
      · exact ⟨d * (dualLift cs w e)⁻¹, by rw [map_mul, map_inv, dualHom_dualLift hφ he, hev,
          mul_inv_rev, inv_inv, mul_inv_cancel_left]⟩

omit [Group W] in
/-- The flag complex of the image under a bijective homomorphism is finitely null. -/
theorem Polyhedron.isFinitelyNull_flag_image {H : Type*} [Group H] {e : G →* H}
    (he : Function.Bijective e) {I : Set G} (h : IsFinitelyNull (flag I)) :
    IsFinitelyNull (flag (e '' I)) := by
  have hc : cosetPiece (e '' I) ((1 : H) : H ⧸ e.range) = flag (e '' I) := by
    refine PreAbstractSimplicialComplex.ext (Set.ext fun σ => ⟨And.left, fun hσ => ⟨hσ, ?_⟩⟩)
    intro v _
    exact QuotientGroup.eq.2 (MonoidHom.mem_range.2 (he.2 _))
  exact hc ▸ isFinitelyNull_cosetPiece he.1 rfl h rfl _

include hφ hprod hnull in
/-- **The flag complex of the interval in the dual Artin group is finitely null**, as soon as
that of some graded image is. -/
theorem isFinitelyNull_flag_dualLift :
    IsFinitelyNull (flag (dualLift cs w '' reflectionInterval cs w)) := by
  let e := MulEquiv.ofBijective (dualHom hφ) (dualHom_bijective hφ hprod hnull)
  have hI : dualLift cs w '' reflectionInterval cs w =
      e.symm.toMonoidHom '' (φ '' reflectionInterval cs w) := by
    rw [image_image]
    refine image_congr fun u hu => ?_
    rw [← dualHom_dualLift hφ hu]
    exact (e.symm_apply_apply _).symm
  rw [hI]
  exact Polyhedron.isFinitelyNull_flag_image e.symm.bijective hnull

end GarsideBaxter
