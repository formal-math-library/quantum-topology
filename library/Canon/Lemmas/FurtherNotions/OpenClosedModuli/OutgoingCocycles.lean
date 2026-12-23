/-
Cocycles on the outgoing collars of a family of surfaces extend to the family.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.AnnularEnds
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.TurnsAtBoundary
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.Finiteness

/-!
# Cocycles on outgoing collars

Every component of a surface has a free boundary or an incoming closed boundary.  So the outgoing
circles are independent in its homology, and all cocycles on the outgoing collars extend.

## Main results

* `FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily.exists_cocycle_outgoing`
* `FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily.exists_cocycle_circle`
-/

open ChainFactorization Set Topology Filter StatementNotions.OpenModuli
open scoped Manifold

universe u

namespace FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily

open FurtherNotions _root_.StatementNotions.OpenModuli.OpenClosedFamily TurnCocycle

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}

/-- The distance of a point of a closed collar from its centre. -/
theorem collarRadius_symm {c o : ℕ} (k : Fin c) (z : annulus) :
    collarRadius (.inl k : Fin c ⊕ Fin o) ((collarAnnulus (o := o) k).symm z).1 = ‖z.1‖ := by
  obtain ⟨x, rfl⟩ := (collarAnnulus (o := o) k).surjective z
  rw [Homeomorph.symm_apply_apply]
  exact (norm_mk_sub x.1.1).symm

/-- An outgoing closed collar as an annulus in the surface. -/
noncomputable def outgoingAnnulus (X : OpenClosedFamily α β n) (b : ExtendedSimplex n)
    (k : Fin β.numClosed) : annulus → X.carrier :=
  X.outgoing (.inl k) b ∘ (collarAnnulus k).symm

/-- The outgoing annuli are open. -/
theorem isOpenEmbedding_outgoingAnnulus (X : OpenClosedFamily α β n) (b : ExtendedSimplex n)
    (k : Fin β.numClosed) : IsOpenEmbedding (outgoingAnnulus X b k) :=
  ((X.isCollar_outgoing (.inl k)).1.isOpenEmbedding b).comp (collarAnnulus k).symm.isOpenEmbedding

/-- The outgoing annuli run out of the surface. -/
theorem outerEnds_outgoingAnnulus (X : OpenClosedFamily α β n) (b : ExtendedSimplex n) :
    outerEnds (outgoingAnnulus X b) ≤ cocompact X.carrier :=
  iSup_le fun k => (X.tendsto_outgoing (.inl k) b).comp <| tendsto_comap_iff.2 <| by
    simpa only [Function.comp_def, collarRadius_symm] using tendsto_comap

/-- There are cocycles that count turns about every outgoing circle. -/
theorem exists_hasTurns (X : OpenClosedFamily α β n) (b : ExtendedSimplex n) (k : Fin β.numClosed) :
    ∃ p, HasTurns (outerEnds (outgoingAnnulus X b)) (outgoingAnnulus X b k p) := by
  have hl := outerEnds_outgoingAnnulus X b
  let p : annulus := ⟨2, by norm_num [annulus]⟩
  obtain ⟨χ, -, hχ, hχ0, -⟩ := exists_isOpenEmbedding_ball (isOpenEmbedding_outgoingAnnulus X b k)
    (isOpen_annulus.mem_nhds p.2)
  refine ⟨p, ?_⟩
  rcases X.nonempty_boundary b (outgoingAnnulus X b k p) with ⟨y, hy, hyb⟩ | ⟨i, z, hz⟩
  · obtain ⟨x, hx, hxT⟩ := exists_hasTurns_of_boundary hl hyb
    refine hxT.of_mem_connectedComponent hl ?_ hχ (congrArg _ hχ0)
    rw [← connectedComponent_eq hx, ← connectedComponent_eq hy]
    exact mem_connectedComponent
  · have h1 := HasTurns.of_inner (g := outgoingAnnulus X b)
      (((X.isCollar_incoming (.inl i)).1.isOpenEmbedding b).comp
        (collarAnnulus i).symm.isOpenEmbedding)
      ((X.tendsto_incoming (.inl i) b).comp <| tendsto_comap_iff.2 <| by
        simpa only [Function.comp_def, collarRadius_symm] using tendsto_comap)
      (fun k z w h => by
        simpa only [collarRadius_symm] using X.radius_le_radius _ _ b _ _ h) (collarAnnulus i z)
    rw [Function.comp, Homeomorph.symm_apply_apply] at h1
    refine h1.of_mem_connectedComponent hl ?_ hχ (congrArg _ hχ0)
    rw [← connectedComponent_eq hz]
    exact mem_connectedComponent

/-- A multiplicative cocycle with values in the integers is an integer cocycle. -/
theorem isRelCocycle_toAdd {M : Type*} [TopologicalSpace M]
    {Ψ : ∀ a b : M, Path a b → Multiplicative ℤ} (hΨ : VanKampen.IsCocycleOn univ Ψ) :
    IsRelCocycle ∅ fun a b p => (Ψ a b p).toAdd := by
  refine ⟨fun p q => congrArg _ (hΨ.1 p q (fun _ => mem_univ _) fun _ => mem_univ _),
    fun {x y p q} h => congrArg _ (hΨ.2 p q (fun _ => mem_univ _) (fun _ => mem_univ _) ?_),
    fun p hp => (hp 0).elim⟩
  exact h.map ⟨fun x => (⟨x, mem_univ x⟩ : (univ : Set M)), by fun_prop⟩

/-- Every member of a family has a cocycle with a given value on every outgoing circle. -/
theorem exists_cocycle_circle (X : OpenClosedFamily α β n) (b : ExtendedSimplex n)
    (w : Fin β.numClosed → ℤ) : ∃ e : relCocycles (∅ : Set X.carrier),
      ∀ k {p : collar (.inl k : Fin β.numClosed ⊕ Fin β.numOpen)} (γ : Path p p),
        (∀ t : unitInterval, (γ t).1.1 =
          !₂[9 + 4 * Real.sin (2 * Real.pi * t), 4 * Real.cos (2 * Real.pi * t)]) →
          e.1 _ _ (γ.map ((X.isCollar_outgoing (.inl k)).1.isOpenEmbedding b).continuous) =
            w k := by
  obtain ⟨Ψ, hΨ, h⟩ := exists_cocycle_of_annuli (isOpenEmbedding_outgoingAnnulus X b)
    (outerEnds_outgoingAnnulus X b) (fun k k' hk z w => X.outgoing_ne _ _
      (Sum.inl_injective.ne hk) _ _ _) (exists_hasTurns X b) w
  refine ⟨⟨_, isRelCocycle_toAdd hΨ⟩, fun k p γ hγ => ?_⟩
  refine (congrArg Multiplicative.toAdd (h k _ ((collarAnnulus k).continuous.comp γ.continuous)
    (by simp) fun t => ?_)).trans ?_
  · simp [outgoingAnnulus]
  · have h1 : ∀ t : unitInterval, ((collarAnnulus k ∘ γ) t).1 =
        4 * Complex.exp (2 * Real.pi * Complex.I * t) := fun t => by
      have h2 : Complex.exp (2 * Real.pi * Complex.I * t) =
          ⟨Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)⟩ := by
        rw [mul_right_comm, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)
      rw [h2]
      refine Complex.ext ?_ ?_
      · show (γ t).1.1 1 = _
        simp [hγ]
      · show (γ t).1.1 0 - 9 = _
        simp [hγ]
    simp only [h1, logTurns_circle (by norm_num : (4 : ℂ) ≠ 0), mul_one]
    rfl

/-- A cocycle of a product with a simplex that vanishes on closed curves in a fibre is a
coboundary. -/
theorem exists_coboundary_of_loops {C : Type} [TopologicalSpace C] (b : ExtendedSimplex n)
    (c : relCocycles (∅ : Set (ExtendedSimplex n × C)))
    (h : ∀ {a : C} (p : Path a a), c.1 _ _ (p.map (fibreMap b).continuous) = 0) :
    ∃ f, relCoboundary ∅ f = c := by
  obtain ⟨u, hu⟩ := (((relRestrict (fibreMap b) (mapsTo_empty _ ∅)).φ₁ c).2.isCocycleOn
    univ).exists_potential_of_loops fun p _ => h p
  refine (isQuis_fibreMap_empty b (mapsTo_empty _ _)).inj₁ c
    ⟨fun x => (u x).toAdd, fun _ h => h.elim⟩ ?_
  ext x y p
  exact ((congrArg Multiplicative.toAdd (hu p fun _ => mem_univ _)).trans (neg_add_eq_sub _ _))

/-- Every cocycle on the outgoing collars is the restriction of one of the family. -/
theorem exists_cocycle_outgoing (X : OpenClosedFamily α β n)
    (c : ∀ k : Fin β.numClosed ⊕ Fin β.numOpen,
      relCocycles (∅ : Set (ExtendedSimplex n × collar k))) :
    ∃ e : relCocycles (∅ : Set (ExtendedSimplex n × X.carrier)), ∀ k {p q} (γ : Path p q),
      e.1 _ _ (γ.map (totalMap (X.isCollar_outgoing k).1).continuous) = (c k).1 _ _ γ := by
  let b : ExtendedSimplex n := Classical.arbitrary _
  choose w hw using fun k => exists_int_of_annulus ((c (.inl k)).2.isCocycleOn univ)
    ((fibreMap b).continuous.comp (collarAnnulus k).symm.continuous) fun _ => mem_univ _
  obtain ⟨Ψ, hΨ, h⟩ := exists_cocycle_of_annuli (isOpenEmbedding_outgoingAnnulus X b)
    (outerEnds_outgoingAnnulus X b) (fun k k' hk z w => X.outgoing_ne _ _
      (Sum.inl_injective.ne hk) _ _ _) (exists_hasTurns X b) w
  let e : relCocycles (∅ : Set (ExtendedSimplex n × X.carrier)) :=
    (relRestrict ⟨_, continuous_snd⟩ (mapsTo_empty _ ∅)).φ₁ ⟨_, isRelCocycle_toAdd hΨ⟩
  have key : ∀ k, ∃ f, relCoboundary ∅ f = c k -
      (relRestrict (totalMap (X.isCollar_outgoing k).1) (mapsTo_empty _ ∅)).φ₁ e := fun k => by
    refine exists_coboundary_of_loops b _ fun {a} p => ?_
    rcases k with k | k
    · have hv := (collarAnnulus k).continuous.comp p.continuous
      have h1 := hw k (p.map (fibreMap b).continuous) hv (by simp) fun t => by simp
      have h2 := h k (((p.map (fibreMap b).continuous).map
        (totalMap (X.isCollar_outgoing (.inl k)).1).continuous).map continuous_snd) hv (by simp)
        fun t => congrArg (X.outgoing (.inl k) b) ((collarAnnulus k).symm_apply_apply _).symm
      exact sub_eq_zero.2 (Multiplicative.ofAdd.injective (h1.trans h2.symm))
    · have : SimplyConnectedSpace (collar (.inr k : Fin β.numClosed ⊕ Fin β.numOpen)) :=
        inferInstanceAs (SimplyConnectedSpace halfAnnulus)
      obtain ⟨u, -, hu⟩ := ((relRestrict (fibreMap b) (mapsTo_empty _ ∅)).φ₁ (c (.inr k) -
        (relRestrict (totalMap (X.isCollar_outgoing (.inr k)).1)
          (mapsTo_empty _ ∅)).φ₁ e)).2.exists_primitive a
      exact (hu p).trans (sub_self _)
  choose f hf using key
  let F : ExtendedSimplex n × X.carrier → ℤ := fun q =>
    ∑ k, Function.extend (totalMap (X.isCollar_outgoing k).1) (f k).1 0 q
  have hF : ∀ k p, F (totalMap (X.isCollar_outgoing k).1 p) = (f k).1 p := fun k p => by
    refine (Finset.sum_eq_single k (f := fun k => Function.extend (totalMap
      (X.isCollar_outgoing k).1) (f k).1 0 _) (fun k' _ hk => Function.extend_apply' _ _ _ ?_)
      fun h => (h (Finset.mem_univ k)).elim).trans
      ((isOpenEmbedding_totalMap _).injective.extend_apply _ _ _)
    rintro ⟨q, hq⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hq
    rw [h₁] at h₂
    exact X.outgoing_ne _ _ hk _ _ _ h₂
  refine ⟨e + relCoboundary ∅ ⟨F, fun _ h => h.elim⟩, fun k p q γ => ?_⟩
  have h1 := congrFun (congrFun (congrFun (congrArg Subtype.val (hf k)) p) q) γ
  show e.1 _ _ _ + (F _ - F _) = _
  rw [hF, hF, ← eq_sub_iff_add_eq']
  exact h1

end FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily
