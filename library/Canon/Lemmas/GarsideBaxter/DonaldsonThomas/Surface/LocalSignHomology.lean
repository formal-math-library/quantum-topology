/-
The local sign of a planar map read on local homology.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.HomotopyUniverse
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.Lemmas.SingularHomology.Reflection
import Canon.Lemmas.Topology.PlanarSign

/-!
# The local sign on local homology

An injective continuous map `g` of an open set of the plane carries the classes of one locally
consistent family of generators of the local homology `H₂(ℂ | c)` to the values of the family or
to their negatives, according to whether `g` preserves orientation in the sense of
`IsOrientationPreservingAt`, that is, to the sign `Complex.localSign`.  The plane is taken in
any universe, so that it can be mapped into a surface of any universe.

On a small punctured disc about `x` the difference `g y - g x` is homotopic to `y - x` through
nonzero values; scaled to a norm between those of the two differences, the homotopy extends by
zero to the disc.  So an orientation-preserving `g` acts on local homology as a translation, and
the conjugation acts as `-1`, since it exchanges two vertices of a triangle around a fixed point.

## Main results

* `GarsideBaxter.DonaldsonThomas.exists_planeFamily`: the family of generators and the action of
  injective continuous maps on it.
-/

open AlgebraicTopology CategoryTheory Set Metric Filter Topology
open scoped ComplexConjugate

universe u

namespace GarsideBaxter.DonaldsonThomas

/-- The plane in the universe `u`. -/
private abbrev Plane : Type u :=
  ULift.{u} ℂ

/-- The translation of the plane that moves `c` to the origin. -/
private noncomputable def shift (c : Plane.{u}) : Plane.{u} ≃ₜ Plane.{u} :=
  Homeomorph.addRight (-c)

/-- The shift on a point. -/
private theorem shift_apply (c z : Plane.{u}) : shift c z = z - c :=
  (sub_eq_add_neg z c).symm

/-- The shift moves the complement of its centre to that of zero. -/
private theorem mapsTo_shift (c : Plane.{u}) :
    MapsTo (shift c : C(Plane.{u}, Plane.{u})) ({c}ᶜ : Set Plane.{u}) ({0}ᶜ : Set Plane.{u}) :=
      fun z hz h =>
  hz (sub_eq_zero.1 ((shift_apply c z).symm.trans h))

/-- The shift is bijective on the homology at a point. -/
private theorem bijective_map_shift (c : Plane.{u}) : Function.Bijective
    (relativeHomology.map ℤ (shift c : C(Plane.{u}, Plane.{u})) (subset_univ _) (subset_univ _)
      (mapsTo_univ _ _) (mapsTo_shift c) 2).hom := by
  have key : ∀ (d : Plane.{u}), shift c c = d →
      ∀ hm : MapsTo (shift c : C(Plane.{u}, Plane.{u})) ({c}ᶜ : Set Plane.{u}) {d}ᶜ,
      Function.Bijective (relativeHomology.map ℤ (shift c : C(Plane.{u}, Plane.{u}))
        (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hm 2).hom := by
    rintro d rfl hm
    exact homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ
      (shift c : C(Plane.{u}, Plane.{u})) (shift c).isOpenEmbedding c isClosed_singleton
      hm 2
  exact key 0 (by rw [shift_apply, sub_self]) (mapsTo_shift c)

/-- A homotopy through nonzero values between two maps of a punctured space extends by zero to
the centre, once it is scaled to a norm between those of the two maps. -/
private theorem exists_homotopy_extend {Y : Type u} [TopologicalSpace Y] [T1Space Y] {v : Y}
    (A B : C(Y, Plane.{u})) (hA : A v = 0) (hB : B v = 0)
    (hH : ∃ H : C({y : Y // y ≠ v} × unitInterval, {z : ℂ // z ≠ 0}),
      (∀ y, (H (y, 0) : ℂ) = (A y).down) ∧ ∀ y, (H (y, 1) : ℂ) = (B y).down) :
    ∃ F : C(Y × unitInterval, Plane.{u}), (∀ y, F (y, 0) = A y) ∧ (∀ y, F (y, 1) = B y) ∧
      ∀ y, y ≠ v → ∀ t, F (y, t) ≠ 0 := by
  classical
  obtain ⟨H, h0, h1⟩ := hH
  set N : Y × unitInterval → ℝ := fun p =>
    (1 - (p.2 : ℝ)) * ‖(A p.1).down‖ + (p.2 : ℝ) * ‖(B p.1).down‖ with hN
  have hAd : Continuous fun y => (A y).down := continuous_uliftDown.comp A.continuous
  have hBd : Continuous fun y => (B y).down := continuous_uliftDown.comp B.continuous
  have hNc : Continuous N := by
    apply Continuous.add <;> fun_prop
  have hNpos : ∀ y, y ≠ v → ∀ t, 0 < N (y, t) := fun y hy t => by
    have ha : 0 < ‖(A y).down‖ := norm_pos_iff.2 (h0 ⟨y, hy⟩ ▸ (H (⟨y, hy⟩, 0)).2)
    have hb : 0 < ‖(B y).down‖ := norm_pos_iff.2 (h1 ⟨y, hy⟩ ▸ (H (⟨y, hy⟩, 1)).2)
    rcases eq_or_lt_of_le t.2.1 with ht | ht
    · simp only [hN, ← ht]
      linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [t.2.2]) ha.le) (mul_pos ht hb)
  set F : Y × unitInterval → ℂ := fun p => if h : p.1 = v then 0 else
    ((N p / ‖(H (⟨p.1, h⟩, p.2) : ℂ)‖ : ℝ) : ℂ) * (H (⟨p.1, h⟩, p.2) : ℂ) with hF
  have hFn : ∀ p, ‖F p‖ = |N p| := by
    rintro ⟨y, t⟩
    by_cases hy : y = v
    · simp [hF, hN, hy, hA, hB]
    · have hn : ‖(H (⟨y, hy⟩, t) : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 (H (⟨y, hy⟩, t)).2
      simp only [hF, dif_neg hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_norm]
      rw [div_mul_cancel₀ _ hn]
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]
    rintro ⟨y, t⟩
    by_cases hy : y = v
    · subst hy
      have hz : F (y, t) = 0 := by simp [hF]
      rw [ContinuousAt, hz]
      refine squeeze_zero_norm (fun p => (hFn p).le) ?_
      have hN0 : N (y, t) = 0 := by simp [hN, hA, hB]
      simpa [hN0, Function.comp_def] using (continuous_abs.comp hNc).tendsto (y, t)
    · have ho : IsOpen {p : Y × unitInterval | p.1 ≠ v} :=
        isOpen_compl_singleton.preimage continuous_fst
      refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_)
        (ho.mem_nhds hy)
      have e : Set.domRestrict {p : Y × unitInterval | p.1 ≠ v} F = fun p =>
          ((N p.1 / ‖(H (⟨p.1.1, p.2⟩, p.1.2) : ℂ)‖ : ℝ) : ℂ) * (H (⟨p.1.1, p.2⟩, p.1.2) : ℂ) := by
        funext p
        simp [hF, Set.domRestrict_apply, dif_neg (show ¬p.1.1 = v from p.2)]
      rw [e]
      have hHc : Continuous fun p : {p : Y × unitInterval // p.1 ≠ v} =>
          (H (⟨p.1.1, p.2⟩, p.1.2) : ℂ) := by fun_prop
      exact ((Complex.continuous_ofReal.comp ((hNc.comp continuous_subtype_val).div hHc.norm
        fun p => norm_ne_zero_iff.2 (H (⟨p.1.1, p.2⟩, p.1.2)).2)).mul hHc)
  refine ⟨⟨fun p => ⟨F p⟩, continuous_uliftUp.comp hFc⟩, fun y => ULift.ext _ _ ?_,
    fun y => ULift.ext _ _ ?_, fun y hy t h => ?_⟩
  · show F (y, 0) = (A y).down
    by_cases hy : y = v
    · simp [hF, hy, hA]
    · have hne : ‖(A y).down‖ ≠ 0 :=
        norm_ne_zero_iff.2 (h0 ⟨y, hy⟩ ▸ (H (⟨y, hy⟩, 0)).2)
      have hNy : N (y, 0) = ‖(A y).down‖ := by simp [hN]
      simp only [hF, dif_neg hy, h0 ⟨y, hy⟩]
      rw [hNy, div_self hne, Complex.ofReal_one, one_mul]
  · show F (y, 1) = (B y).down
    by_cases hy : y = v
    · simp [hF, hy, hB]
    · have hne : ‖(B y).down‖ ≠ 0 :=
        norm_ne_zero_iff.2 (h1 ⟨y, hy⟩ ▸ (H (⟨y, hy⟩, 1)).2)
      have hNy : N (y, 1) = ‖(B y).down‖ := by simp [hN]
      simp only [hF, dif_neg hy, h1 ⟨y, hy⟩]
      rw [hNy, div_self hne, Complex.ofReal_one, one_mul]
  · have h' : F (y, t) = 0 := congrArg ULift.down h
    have := hFn (y, t)
    rw [h', norm_zero, abs_of_pos (hNpos y hy t)] at this
    exact (hNpos y hy t).ne this

/-- The vertices of a triangle around the origin which the conjugation exchanges. -/
private noncomputable def triangle : Fin 3 → Plane.{u} :=
  ![⟨-(1 / 3) + Complex.I⟩, ⟨-(1 / 3) - Complex.I⟩, ⟨2 / 3⟩]

/-- The conjugation of the plane. -/
private noncomputable def conjMap : C(Plane.{u}, Plane.{u}) :=
  ⟨fun z => ⟨conj z.down⟩, continuous_uliftUp.comp
    (Complex.continuous_conj.comp continuous_uliftDown)⟩

/-- Conjugation of the plane is injective. -/
private theorem conjMap_injective : Function.Injective (conjMap : Plane.{u} → Plane.{u}) :=
    fun _ _ h =>
  ULift.ext _ _ ((starRingEnd ℂ).injective (congrArg ULift.down h))

/-- Conjugation fixes the complement of zero. -/
private theorem mapsTo_conjMap :
    MapsTo conjMap ({0}ᶜ : Set Plane.{u}) ({0}ᶜ : Set Plane.{u}) := fun _ hz h =>
  hz (conjMap_injective (h.trans (ULift.ext _ _ (map_zero (starRingEnd ℂ)).symm)))

/-- The local homology at the origin has a generator which the conjugation sends to its
negative. -/
private theorem exists_generator : ∃ κ : homologyAlong ℤ ({0} : Set Plane.{u}) 2,
    Submodule.span ℤ {κ} = ⊤ ∧
      (relativeHomology.map ℤ conjMap (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
        mapsTo_conjMap 2).hom κ = -κ := by
  have hdim : Module.finrank ℝ Plane.{u} = 2 := by
    rw [(ULift.moduleEquiv (R := ℝ) (M := ℂ)).finrank_eq, Complex.finrank_real_complex]
  have : FiniteDimensional ℝ Plane.{u} := FiniteDimensional.of_finrank_eq_succ hdim
  have hind : LinearIndependent ℝ fun i : Fin 2 => triangle i.succ - (triangle 0 : Plane.{u}) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' := congrArg ULift.down hc
    have hre := congrArg Complex.re hc'
    have him := congrArg Complex.im hc'
    simp [triangle, Fin.sum_univ_two] at hre him
    have : c 1 = 0 := hre.resolve_right (by norm_num)
    intro i
    fin_cases i
    · show c 0 = 0
      rw [this] at him
      linarith
    · exact this
  let w := basisOfLinearIndependentOfCardEqFinrank hind (by simp [hdim])
  have hw : ∀ i, w i = triangle i.succ - (triangle 0 : Plane.{u}) := fun i => by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  have h0 : SingularSimplex.affine triangle (stdSimplexCentre 1) = (0 : Plane.{u}) := by
    refine ULift.ext _ _ ?_
    rw [SingularSimplex.affine_apply]
    show (∑ i : Fin 3, stdSimplexCentre 1 i • triangle i).down = 0
    rw [Fin.sum_univ_three]
    simp only [stdSimplexCentre_apply, triangle]
    apply Complex.ext <;> simp
    norm_num
  have hq : (0 : Plane.{u}) ∈ openSimplex triangle := h0 ▸ affine_mem_openSimplex _ fun k => by
    rw [stdSimplexCentre_apply]
    positivity
  refine ⟨_, eq_top_iff.2 fun α _ => Submodule.mem_span_singleton.2
    ((relativeHomology.bijective_smul_ofSimplex_affine ℤ triangle w hw hq).2 α), ?_⟩
  have hface : ∀ (i : Fin 3) (x : stdSimplex ℝ (Fin 2)),
      SingularSimplex.affine triangle (stdFace i x) ∈ ({0}ᶜ : Set Plane.{u}) := fun i x hx =>
    affine_notMem_openSimplex triangle w hw ⟨i, stdFace_apply_self i x⟩
      ((show _ = _ from hx) ▸ hq)
  have hmap := relativeHomology.map_ofSimplex ℤ (subset_univ ({0}ᶜ : Set Plane.{u})) 2 conjMap
    (subset_univ ({0}ᶜ : Set Plane.{u})) (mapsTo_univ _ _) mapsTo_conjMap
    (SingularSimplex.affine triangle) (fun _ => mem_univ _)
    (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ 1 _ (fun _ => mem_univ _) hface)
  have hswap := relativeHomology.ofSimplex_affine_swap ℤ (k := 1) triangle
    (B := ({0}ᶜ : Set Plane.{u})) (fun j v hv t ht =>
      affine_notMem_openSimplex_of_forall_ne triangle w hw j v hv t
        ((show _ = _ from ht) ▸ hq))
  have hcomp : conjMap.comp (SingularSimplex.affine triangle) =
      SingularSimplex.affine (triangle ∘ Equiv.swap (0 : Fin 3) 1 : Fin 3 → Plane.{u}) := by
    ext t
    show conj (SingularSimplex.affine triangle t).down =
      (SingularSimplex.affine (triangle ∘ Equiv.swap (0 : Fin 3) 1) t).down
    rw [SingularSimplex.affine_apply, SingularSimplex.affine_apply]
    show conj (∑ i : Fin 3, t i • triangle i).down =
      (∑ i : Fin 3, t i • (triangle ∘ Equiv.swap (0 : Fin 3) 1) i).down
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [triangle, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide)
        (show (2 : Fin 3) ≠ 1 by decide)]
    apply Complex.ext <;> simp [map_ofNat]
  rw [hmap, hcomp]
  exact hswap

/-- A class at zero spreads to a consistent family by translation. -/
private theorem exists_translationFamily (κ : homologyAlong ℤ ({0} : Set Plane.{u}) 2) :
    ∃ ν : ∀ c : Plane.{u}, homologyAlong ℤ ({c} : Set Plane.{u}) 2, IsLocallyConsistent ℤ 2 ν ∧
      ∀ c, (relativeHomology.map ℤ (shift c : C(Plane.{u}, Plane.{u})) (subset_univ _)
        (subset_univ _)
        (mapsTo_univ _ _) (mapsTo_shift c) 2).hom (ν c) = κ := by
  obtain ⟨ν, hν0, hball⟩ := homologyAlong.exists_family_of_singleton ℤ (0 : Plane.{u}) 2 κ
  refine ⟨ν, fun c => ?_, fun c => ?_⟩
  · obtain ⟨z, hz⟩ := hball (‖c‖ + 1)
    refine ⟨ball 0 (‖c‖ + 1), isOpen_ball, by simp, (homologyAlong.restrict ℤ
      ball_subset_closedBall 2).hom z, fun y hy => ?_⟩
    rw [homologyAlong.restrict_restrict]
    exact hz y (ball_subset_closedBall hy)
  · obtain ⟨z, hz⟩ := hball ‖c‖
    have hc : c ∈ closedBall (0 : Plane.{u}) ‖c‖ := by simp
    have hseg : ∀ t : unitInterval, (t : ℝ) • c ∈ closedBall (0 : Plane.{u}) ‖c‖ := fun t => by
      simp only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_left (norm_nonneg c) t.2.2
    have hm0 : MapsTo (ContinuousMap.id Plane.{u}) (closedBall (0 : Plane.{u}) ‖c‖)ᶜ
        ({0}ᶜ : Set Plane.{u}) :=
      fun z hz h => hz (by rw [show z = 0 from h]; exact mem_closedBall_self (norm_nonneg c))
    have hm1 : MapsTo (shift c : C(Plane.{u}, Plane.{u})) (closedBall (0 : Plane.{u}) ‖c‖)ᶜ
        ({0}ᶜ : Set Plane.{u}) :=
      fun z hz h => hz (by
        rw [show z = c from sub_eq_zero.1 ((shift_apply c z).symm.trans h)]; exact hc)
    have hhom := relativeHomology_map_eq_of_homotopy ℤ hm0 hm1
      ⟨fun p => p.1 - (p.2 : ℝ) • c, by fun_prop⟩ (fun z => by simp)
      (fun z => by simp [shift_apply]) (fun z hz t h => hz (by
        rw [show z = (t : ℝ) • c from sub_eq_zero.1 h]; exact hseg t)) 2
    rw [← hz c hc, ← hν0, ← hz 0 (mem_closedBall_self (norm_nonneg c))]
    refine (relativeHomology.map_map_eq_map_map ℤ (ContinuousMap.id Plane.{u})
      (shift c : C(Plane.{u}, Plane.{u}))
      (shift c : C(Plane.{u}, Plane.{u})) (ContinuousMap.id Plane.{u})
      (ContinuousMap.ext fun _ => rfl)
      (subset_univ _) (subset_univ _) (subset_univ ({0}ᶜ : Set Plane.{u})) (subset_univ _) _ _ _ _
      (mapsTo_univ _ _) hm1 (mapsTo_univ _ _) (fun _ h => h) 2 z).trans ?_
    rw [← hhom]
    refine (congrArg (fun φ : relativeHomology ℤ univ ({0}ᶜ : Set Plane.{u}) (subset_univ _) 2
      ⟶ relativeHomology ℤ univ ({0}ᶜ : Set Plane.{u}) (subset_univ _) 2 => φ.hom _)
      (relativeHomology.map_id ℤ (subset_univ ({0}ᶜ : Set Plane.{u}))
        (mapsTo_univ (ContinuousMap.id Plane.{u}) _) (fun _ h => h) 2)).trans rfl

/-- An injective map followed by the translation of the image of a point to the origin induces
the composite of the two induced maps. -/
private theorem map_shift_map {V W : Type u} [TopologicalSpace V] [TopologicalSpace W]
    (K : C(W, Plane.{u})) (hK : Function.Injective K) (j : C(V, W))
    (hj : Function.Injective j) (w : V) (β : homologyAlong ℤ ({w} : Set V) 2)
    (hm : MapsTo ((shift (K (j w)) : C(Plane.{u}, Plane.{u})).comp (K.comp j))
      ({w}ᶜ : Set V) ({0}ᶜ : Set Plane.{u})) :
    (relativeHomology.map ℤ (shift (K (j w)) : C(Plane.{u}, Plane.{u})) (subset_univ _)
      (subset_univ _) (mapsTo_univ _ _) (mapsTo_shift (K (j w))) 2).hom
      ((homologyAlong.map ℤ (K ∘ j) (K.continuous.comp j.continuous) (hK.comp hj) w 2).hom β) =
    (relativeHomology.map ℤ ((shift (K (j w)) : C(Plane.{u}, Plane.{u})).comp (K.comp j))
      (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hm 2).hom β :=
  (congrArg (fun φ => φ.hom β) (relativeHomology.map_comp ℤ (K.comp j)
    (shift (K (j w)) : C(Plane.{u}, Plane.{u})) (subset_univ _)
    (subset_univ ({K (j w)}ᶜ : Set Plane.{u})) (subset_univ _) (mapsTo_univ _ _)
    (fun y (hy : y ∈ ({w}ᶜ : Set V)) (h : K (j y) = K (j w)) => hy (hj (hK h)))
    (mapsTo_univ _ _) (mapsTo_shift (K (j w))) 2)).symm

/-- **The local sign on local homology.**  The plane has a locally consistent family `ν` of
generators of its local homology such that every injective continuous map `G` of an open set,
read by `g`, carries `ν` to `ν` where `g` preserves orientation and to `-ν` elsewhere. -/
theorem exists_planeFamily :
    ∃ ν : ∀ c : (ULift.{u} ℂ), homologyAlong ℤ ({c} : Set (ULift.{u} ℂ)) 2,
      IsLocallyConsistent ℤ 2 ν ∧ (∀ c, Submodule.span ℤ {ν c} = ⊤) ∧
      ∀ (g : ℂ → ℂ) {U : Set (ULift.{u} ℂ)}, IsOpen U → ∀ (G : ↥U → ULift.{u} ℂ)
        (hc : Continuous G)
        (hi : Function.Injective G), (∀ v, (G v).down = g (v : (ULift.{u} ℂ)).down) →
        ∀ (v : U) (α : homologyAlong ℤ ({v} : Set U) 2),
          (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective v 2).hom α
              = ν v →
            (IsOrientationPreservingAt g (v : (ULift.{u} ℂ)).down →
              (homologyAlong.map ℤ G hc hi v 2).hom α = ν (G v)) ∧
            (¬IsOrientationPreservingAt g (v : (ULift.{u} ℂ)).down →
              (homologyAlong.map ℤ G hc hi v 2).hom α = -ν (G v)) := by
  obtain ⟨κ, hκ, hconj⟩ := exists_generator.{u}
  obtain ⟨ν, hνc, hν⟩ := exists_translationFamily κ
  refine ⟨ν, hνc, fun c => eq_top_iff.2 fun α _ => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 (hκ.symm ▸ Submodule.mem_top :
      (relativeHomology.map ℤ (shift c : C(Plane.{u}, Plane.{u})) (subset_univ _)
        (subset_univ _) (mapsTo_univ _ _) (mapsTo_shift c) 2).hom α ∈ _)
    refine Submodule.mem_span_singleton.2 ⟨m, (bijective_map_shift c).1 ?_⟩
    refine (LinearMap.map_smul _ _ _).trans ?_
    rw [hν c]
    exact hm
  intro g U hU G hc hi hG v α hα
  have pos : ∀ (g' : ℂ → ℂ) (G' : ↥U → Plane.{u}) (hc' : Continuous G')
      (hi' : Function.Injective G'),
      (∀ v, (G' v).down = g' (v : Plane.{u}).down) →
        IsOrientationPreservingAt g' (v : Plane.{u}).down →
      (homologyAlong.map ℤ G' hc' hi' v 2).hom α = ν (G' v) := by
    intro g' G' hc' hi' hG' hop
    obtain ⟨-, ε, hε, φ, ψ, hφ, hψ, ⟨Φ⟩⟩ := hop
    set V : Set U := {y | (y : Plane.{u}).down ∈ ball (v : Plane.{u}).down ε}
    have hVo : IsOpen V :=
      isOpen_ball.preimage (continuous_uliftDown.comp continuous_subtype_val)
    have hvV : v ∈ V := mem_ball_self hε
    set j : C(V, U) := ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨β, hβ⟩ := (homologyAlong.bijective_map ℤ (Subtype.val : V → U)
      hVo.isOpenEmbedding_subtypeVal ⟨v, hvV⟩ 2).2 α
    set A : C(V, Plane.{u}) := (shift (G' v) : C(Plane.{u}, Plane.{u})).comp
      ((⟨G', hc'⟩ : C(U, Plane.{u})).comp j)
    set B : C(V, Plane.{u}) := (shift (v : Plane.{u}) : C(Plane.{u}, Plane.{u})).comp
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, Plane.{u})).comp j)
    have hne : ∀ y : {y : V // y ≠ ⟨v, hvV⟩},
        (y.1.1 : Plane.{u}).down ∈ ball (v : Plane.{u}).down ε \ {(v : Plane.{u}).down} := fun y =>
      ⟨y.1.2, fun h => y.2 (Subtype.ext (Subtype.ext (ULift.ext _ _ h)))⟩
    obtain ⟨F, hF0, hF1, hFne⟩ := exists_homotopy_extend A B (v := ⟨v, hvV⟩)
      (by simp [A, j, shift_apply]) (by simp [B, j, shift_apply])
      ⟨(⟨fun p => Φ (p.2, ⟨_, hne p.1⟩), by fun_prop⟩), fun y => by
          simp only [ContinuousMap.coe_mk, Φ.apply_zero, hφ]
          simp [A, j, shift_apply, hG'], fun y => by
          simp only [ContinuousMap.coe_mk, Φ.apply_one, hψ]
          simp [B, j, shift_apply]⟩
    have hmA : MapsTo A ({⟨v, hvV⟩}ᶜ : Set V) ({0}ᶜ : Set Plane.{u}) := fun y hy =>
      mapsTo_shift _ fun h => hy (Subtype.ext (hi' h))
    have hmB : MapsTo B ({⟨v, hvV⟩}ᶜ : Set V) ({0}ᶜ : Set Plane.{u}) := fun y hy =>
      mapsTo_shift _ fun h => hy (Subtype.ext (Subtype.ext h))
    have hAB := relativeHomology_map_eq_of_homotopy ℤ hmA hmB F hF0 hF1 (fun y hy => hFne y hy) 2
    apply (bijective_map_shift (G' v)).1
    rw [hν (G' v), ← hβ]
    refine (congrArg _ (homologyAlong.map_map ℤ _ continuous_subtype_val Subtype.val_injective G'
      hc' hi' ⟨v, hvV⟩ 2 β)).trans ?_
    refine (map_shift_map (⟨G', hc'⟩ : C(U, Plane.{u})) hi' j Subtype.val_injective
      ⟨v, hvV⟩ β hmA).trans ((congrArg (fun φ => φ.hom β) hAB).trans ?_)
    refine (map_shift_map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, Plane.{u}))
      Subtype.val_injective j Subtype.val_injective ⟨v, hvV⟩ β hmB).symm.trans ?_
    rw [← homologyAlong.map_map ℤ _ j.continuous Subtype.val_injective]
    exact (congrArg _ ((congrArg _ hβ).trans hα)).trans (hν _)
  refine ⟨pos g G hc hi hG, fun hnot => ?_⟩
  have hVc : ContinuousOn g (ULift.up ⁻¹' U) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_uliftDown.comp (hc.comp (Continuous.subtype_mk
      (continuous_uliftUp.comp continuous_subtype_val) fun z => z.2))).congr fun z => hG ⟨_, z.2⟩
  have hVi : InjOn g (ULift.up ⁻¹' U) := fun a ha b hb h => congrArg (fun w : U => w.1.down)
    (hi (a₁ := ⟨⟨a⟩, ha⟩) (a₂ := ⟨⟨b⟩, hb⟩) (ULift.ext _ _ (by rw [hG, hG]; exact h)))
  have hop := (Complex.isOrientationPreservingAt_or_conj (hU.preimage continuous_uliftUp) hVc hVi
    (x := (v : Plane.{u}).down) v.2).resolve_left hnot
  have h := pos (fun z => conj (g z)) (conjMap ∘ G) (conjMap.continuous.comp hc)
    (conjMap_injective.comp hi) (fun w => congrArg conj (hG w)) hop
  rw [← homologyAlong.map_map ℤ G hc hi conjMap conjMap.continuous conjMap_injective v 2 α] at h
  have hneg : ∀ c, (homologyAlong.map ℤ conjMap conjMap.continuous conjMap_injective c 2).hom (ν c)
      = -ν (conjMap c) := fun c => by
    apply (bijective_map_shift (conjMap c)).1
    rw [map_neg, hν]
    refine (relativeHomology.map_map_eq_map_map ℤ conjMap
      (shift (conjMap c) : C(Plane.{u}, Plane.{u}))
      (shift c : C(Plane.{u}, Plane.{u})) conjMap ?_ (subset_univ _) (subset_univ _) (subset_univ _)
      (subset_univ _) _ _ _ _ (mapsTo_univ _ _) (mapsTo_shift c) (mapsTo_univ _ _) mapsTo_conjMap
      2 (ν c)).trans ((congrArg _ (hν c)).trans hconj)
    ext z
    simp [shift_apply, conjMap]
  apply (homologyAlong.bijective_map ℤ conjMap (Homeomorph.isOpenEmbedding
    ((Homeomorph.ulift.trans Complex.conjCLE.toHomeomorph).trans Homeomorph.ulift.symm))
      (G v) 2).1
  rw [map_neg, hneg, neg_neg]
  exact h

end GarsideBaxter.DonaldsonThomas
