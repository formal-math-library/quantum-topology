/-
An invariant of homology cylinders of degree one from representations in groups of class two.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkingInvariance
import Canon.Lemmas.FurtherTheory.HomologyCylinders.DegreeOne.OneSurgery
import Canon.Lemmas.FurtherTheory.HomologyCylinders.DegreeOne.TwoSurgeries
import Canon.Lemmas.FurtherTheory.HomologyCylinders.InfiniteOrder
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Families

/-!
# An invariant of degree one

Let `τ` be a representation of the bottom surface in a group of class two and `w` a loop in the
boundary of the cylinders.  The value on `w` of the extension of `τ` to a homology cylinder is an
invariant of the cylinder.  If `R₁` and `R₂` are the results of surgery on `M` along two disjoint
Y-graphs and `R` is that of both surgeries, then `u(R) = u(R₁) * u(M)⁻¹ * u(R₂)`.  So the central
coordinate of the invariant has degree one.

## Main results

* `FurtherTheory.HomologyCylinders.exists_bottomValue`: the invariant.
* `FurtherTheory.HomologyCylinders.isDegreeLE_one_of_bottomValue`: its degree.
-/

open AlgebraicTopology Set Clasper FiniteTypeFoundations
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace FurtherTheory.HomologyCylinders

variable {g : ℕ} {M₀ : LagrangianClass g g} {H : Type} [Group H] {p : standardSurface g} {α : Type}

/-- If one member of a Y-equivalence class is a homology cylinder, then all members are. -/
theorem isHomologyCylinder_of_yGraphClass {M N : Cobordism g g} (hM : M.IsHomologyCylinder)
    {a b : yGraphClass M₀} (ha : Quot.mk _ M = a.1.1) (hb : Quot.mk _ N = b.1.1) :
    N.IsHomologyCylinder := by
  have h : YkEquivalent 1 a.1.1 b.1.1 := (a.2.symm.trans _ _ _ b.2).mono
    fun _ _ ⟨A, B, hA, hB, h⟩ => ⟨A, B, hA, hB, Cobordism.IsYGraphSurgery.isYkSurgery_one h⟩
  rw [← ha, ← hb] at h
  exact h.isHomologyCylinder hM

/-- **The value of the extension from the bottom** on a loop of the boundary is an invariant of the
homology cylinders. -/
theorem exists_bottomValue (hM₀ : ∀ N : Cobordism g g, ∀ c : yGraphClass M₀, Quot.mk _ N = c.1.1 →
      N.IsHomologyCylinder)
    (e : FreeGroup α ≃* FundamentalGroup (standardSurface g) p) {m : ℕ}
    (hH : (⊤ : Subgroup H).lowerCentralSeries m = ⊥) (τ : PathTransport (standardSurface g) H)
    (w : Path (modelBottom g g p) (modelBottom g g p)) :
    ∃ u : yGraphClass M₀ → H, ∀ c (N : Cobordism g g), Quot.mk _ N = c.1.1 →
      ∀ s : PathTransport N.carrier H,
        (∀ v : Path p p, s.toFun (v.map N.bottom.continuous) = τ.toFun v) →
          s.toFun (w.map N.param.continuous) = u c := by
  choose N hN using fun c : yGraphClass M₀ => Quot.exists_rep c.1.1
  choose s hs using fun c => exists_transport_bottom (hM₀ _ c (hN c)) e hH τ
  refine ⟨fun c => (s c).toFun (w.map (N c).param.continuous), fun c N' hN' s' hs' => ?_⟩
  obtain ⟨F, hF, -⟩ := Cobordism.equivalent_of_mk_eq (hN'.trans (hN c).symm)
  have h := toFun_eq_of_bottom (hM₀ _ c hN') e hH (s := s')
    (t := (s c).comap (F : C(N'.carrier, (N c).carrier))) (fun v => (hs' v).trans
      ((hs c v).symm.trans ((s c).toFun_congr _ _ fun i => (hF _).symm)))
    (w.map N'.param.continuous)
  exact h.trans ((s c).toFun_congr _ _ fun i => hF _)

/-- **An invariant of degree one.**  Let `φ` be a function on a group of class two which is additive
on central differences.  Then `φ`, applied to the value of the extension from the bottom on a loop
of the boundary, has degree one. -/
theorem isDegreeLE_one_of_bottomValue (hM₀ : ∀ N : Cobordism g g, ∀ c : yGraphClass M₀,
      Quot.mk _ N = c.1.1 → N.IsHomologyCylinder)
    (e : FreeGroup α ≃* FundamentalGroup (standardSurface g) p)
    (hH : ∀ a b c : H, ⁅⁅a, b⁆, c⁆ = 1) (τ : PathTransport (standardSurface g) H)
    {w : Path (modelBottom g g p) (modelBottom g g p)} {V : Type*} [AddCommGroup V] {φ : H → V}
    (hφ : ∀ x y z, Abelianization.of x = Abelianization.of y → φ (x * y⁻¹ * z) = φ x - φ y + φ z)
    {u : yGraphClass M₀ → H} (hu : ∀ c (N : Cobordism g g), Quot.mk _ N = c.1.1 →
      ∀ s : PathTransport N.carrier H,
        (∀ v : Path p p, s.toFun (v.map N.bottom.continuous) = τ.toFun v) →
          s.toFun (w.map N.param.continuous) = u c) :
    IsDegreeLE (yGraphClass M₀) 1 fun c => φ (u c) := by
  intro c M hM P G U κ R W hG hd hR
  have hH2 := lowerCentralSeries_two_eq_bot hH
  have hH' : commutator H ≤ Subgroup.center H := Subgroup.commutator_le.2 fun x _ y _ =>
    Subgroup.mem_center_iff.2 fun z => (commutatorElement_eq_one_iff_mul_comm.1 (hH x y z)).symm
  obtain ⟨t, ht⟩ := exists_transport_bottom (hM₀ _ c hM) e hH2 τ
  have h0 : W ∅ = c := Subtype.ext (Subtype.ext ((hR ∅).1.symm.trans (Eq.trans (Quot.sound
    ((hR ∅).2.equivalent_of_isFramedTubes (isFramedTubes_sigma (G := fun i : (∅ : Finset (Fin 2)) =>
      G i) (fun i => (hG i).2) fun i j hij => hd (Subtype.val_injective.ne hij))
        (isSurgeryRelBoundary_self_of_isEmpty _ _))) hM)))
  have h1 : ∀ i, M.IsSurgeryAlong P (κ i) (R {i}) := fun i => by
    let e : Fin (G i).numEdges × Bool → Σ j : ({i} : Finset (Fin 2)), Fin (G j).numEdges × Bool :=
      fun x => ⟨⟨i, Finset.mem_singleton_self i⟩, x⟩
    refine (SurgeryBracket.isSurgeryAlong_iff_of_bijective (e := e) ⟨fun x y h => ?_, ?_⟩
      fun _ => rfl).2 (hR {i}).2
    · simpa [e] using h
    · rintro ⟨⟨j, hj⟩, x⟩
      obtain rfl := Finset.mem_singleton.1 hj
      exact ⟨x, rfl⟩
  have h2 : M.IsSurgeryAlong P (Sigma.uncurry κ) (R Finset.univ) := by
    let e : (Σ j, Fin (G j).numEdges × Bool) → Σ j : (Finset.univ : Finset (Fin 2)),
      Fin (G j).numEdges × Bool := fun x => ⟨⟨x.1, Finset.mem_univ _⟩, x.2⟩
    exact (SurgeryBracket.isSurgeryAlong_iff_of_bijective (e := e)
      ⟨fun x y h => by simpa [e, Sigma.ext_iff] using h, fun ⟨⟨j, hj⟩, x⟩ => ⟨⟨j, x⟩, rfl⟩⟩
      fun _ => rfl).2 (hR Finset.univ).2
  choose s r K hK hKU hsb hr hrt hrs using fun i => exists_transport_of_isSurgeryAlong (hG i).1
    (hG i).2 (h1 i) (hM₀ _ _ (hR {i}).1) hH2 e t
  let bd : ∀ i, C(modelSurface g g, P.coreComplement (κ i)) := fun i =>
    ⟨fun y => ⟨M.param y, (h1 i).2.1 y⟩, M.param.continuous.subtype_mk _⟩
  obtain ⟨s', hs'⟩ := exists_transport_of_pair hG hd h2 hH' t r hK hKU hr (fun i => hrt i) bd
    fun _ _ => rfl
  have hval : ∀ {x y : modelSurface g g} (q : Path x y), s'.toFun (q.map (R _).param.continuous) =
      (s 0).toFun (q.map (R {0}).param.continuous) * (t.toFun (q.map M.param.continuous))⁻¹ *
        (s 1).toFun (q.map (R {1}).param.continuous) := fun q => by
    rw [hs', hrs 0 (q.map (bd 0).continuous) q fun _ => rfl,
      hrs 1 (q.map (bd 1).continuous) q fun _ => rfl]
  have hus : ∀ i, (s i).toFun (w.map (R {i}).param.continuous) = u (W {i}) := fun i =>
    hu _ _ (hR {i}).1 (s i) fun v => (hsb i v).trans (ht v)
  have hut : t.toFun (w.map M.param.continuous) = u (W ∅) := h0 ▸ hu _ _ hM t ht
  have hu2 : u (W Finset.univ) = u (W {0}) * (u (W ∅))⁻¹ * u (W {1}) := by
    rw [← hus, ← hus, ← hut, ← hval]
    refine (hu _ _ (hR Finset.univ).1 s' fun v => (hval (v.map (modelBottom g g).continuous)).trans
      ((congrArg₂ (· * ·) (congrArg₂ (fun a b => a * b⁻¹) ((hsb 0 v).trans (ht v)) (ht v))
        ((hsb 1 v).trans (ht v))).trans ?_)).symm
    simp
  have hab : Abelianization.of (u (W {0})) = Abelianization.of (u (W ∅)) := by
    rw [← hus, ← hut, ← hrs 0 (w.map (bd 0).continuous) w fun _ => rfl]
    exact hrt 0 _ fun _ => P.param_notMem_image _ _
  rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [hu2, hφ _ _ _ hab]
  simp
  abel

end FurtherTheory.HomologyCylinders

end
