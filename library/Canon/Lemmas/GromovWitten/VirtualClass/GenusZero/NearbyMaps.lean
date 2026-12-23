/-
Stable maps of genus zero near a given one.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.AdaptedDiscs
import Canon.Lemmas.GromovWitten.VirtualClass.AddMarksModel
import Canon.Lemmas.GromovWitten.VirtualClass.Compact.LimitFibreMap
import Canon.Lemmas.GromovWitten.VirtualClass.ForgetMarks
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.SimplePoles
import Canon.Lemmas.GromovWitten.VirtualClass.ModelParameters
import Canon.Lemmas.GromovWitten.VirtualClass.NearbyFibre

/-!
# Nearby stable maps of genus zero

Mark the domain of a stable map of genus zero by the fibres over two points and by one point over a
third one.  Every stable curve near this one arises in the same way from a stable map near the given
one: there is a function on it with these zeros and poles and the value `1` at the last marked
point, it is near the given map, and it takes the value `1` near the other points of the third
fibre.

## Main results

* `GromovWitten.FixedMaps.StableMap.exists_isFibreMap_of_hasMarkPoles`: functions with simple poles
  as maps with marked fibres.
* `GromovWitten.FixedMaps.StableMap.IsFibreCurve.eventually_exists_keepsMarks`: the nearby maps.
-/

open Filter Function OnePoint Set Topology StableMappingClass.Moduli
open StableMappingClass.Moduli.CoverDiscs Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace StableMappingClass.Moduli

variable {g k m n : ℕ}

/-- The number of marked points may be written in another way. -/
theorem exists_keepsMarks_cast (h : m = n) (E : StableNodalCurve g n) :
    ∃ D : StableNodalCurve g m, KeepsMarks E (Fin.cast h) D := by
  subst h
  exact ⟨E, biholRefl _, by simp [biholRefl], fun _ => rfl⟩

/-- The inverse of a map carries pairs of points back. -/
theorem image_map_biholSymm {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {e : RiemannSurface.Biholomorph X Y}
    {A : Set (Sym2 X)} {B : Set (Sym2 Y)} (h : Sym2.map e.toEquiv '' A = B) :
    Sym2.map (biholSymm e).toEquiv '' B = A := by
  rw [← h, ← image_comp]
  exact (image_congr' fun z => by induction z; simp [biholSymm]).trans (image_id _)

/-- A stable curve that stays stable with its first marked points only is the curve with these
points, with the other ones as further marked points. -/
theorem exists_keepsMarks_addMarks {E : StableNodalCurve g n} {D : StableNodalCurve g m}
    {e : RiemannSurface.Biholomorph D.carrier E.carrier}
    (he : Sym2.map e.toEquiv '' D.nodePairs = E.nodePairs) (h : n = m + k)
    (hm : ∀ i, e.toEquiv (D.mark i) = E.mark (Fin.cast h.symm (Fin.castAdd k i))) :
    ∃ hx hs, KeepsMarks (D.addMarks (fun j => e.toEquiv.symm (E.mark (Fin.cast h.symm
      (Fin.natAdd m j)))) hx hs) (Fin.cast h) E := by
  subst h
  obtain ⟨hx, hs, -⟩ := exists_isomorphic_addMarks he hm fun j => e.toEquiv.apply_symm_apply _
  refine ⟨hx, hs, biholSymm e, image_map_biholSymm he, fun i => ?_⟩
  induction i using Fin.addCases with
  | left i =>
    exact (e.toEquiv.symm_apply_eq.2 (hm i).symm).trans (D.mark_addMarks_castAdd _ hx hs i).symm
  | right j => exact (D.mark_addMarks_natAdd _ hx hs j).symm

end StableMappingClass.Moduli

namespace GromovWitten

/-- A biholomorphism that carries nodes to nodes and poles to poles carries functions with simple
poles at marked points to such functions. -/
theorem HasMarkPoles.comp_biholomorph {g m n : ℕ} {C : StableNodalCurve g n}
    {D : StableNodalCurve g m} {e : RiemannSurface.Biholomorph C.carrier D.carrier}
    (he : Sym2.map e.toEquiv '' C.nodePairs = D.nodePairs) {u : Fin m → ℂ} {v : Fin n → ℂ}
    (hv : e.toEquiv '' (C.mark '' {i | v i ≠ 0}) = D.mark '' {i | u i ≠ 0}) {f : D.carrier → ℂ}
    (h : HasMarkPoles D (fun _ => 1) u f) :
    HasMarkPoles C (fun _ => 1) v (f ∘ e.toEquiv) where
  pos _ := one_pos
  mdifferentiableAt x hx := (h.mdifferentiableAt _ fun i hi hix => by
    obtain ⟨_, ⟨j, hj, rfl⟩, hjx⟩ := hv.ge ⟨i, hi, rfl⟩
    exact hx j hj (e.toEquiv.injective (hjx.trans hix))).comp x (e.mdifferentiable_toFun x)
  order_mark i hi := by
    obtain ⟨j, hj, hji⟩ := hv.le ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    rw [comp_def, order_comp_biholomorph, ← hji]
    exact h.order_mark j hj
  node_eq k := by
    obtain ⟨k', hk'⟩ : s(e.toEquiv (C.node k).1, e.toEquiv (C.node k).2) ∈ D.nodePairs :=
      he ▸ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact FixedMaps.StableMap.apply_eq_of_mk_eq (F := f) hk' (h.node_eq k')

/-- **Hurwitz's theorem on model curves**: let functions on the curves `D(w)` converge on the core,
off the discs.  Then they take the value of the limit at a point `x` at points that tend to `x`, if
the limit is not constant near `x`, on components where they are not constant. -/
theorem exists_tendsto_ofCore_eq {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C}
    {α : Type*} {l : Filter α} [l.NeBot] {w : α → Param F.crit C.nodes n} {hw : ∀ a, ‖w a‖ < 1 / 8}
    {hN : ∃ f P r, F.Normalises f P r} {R : ∀ a, Fin n → F.Carrier (w a) (hw a) → ℂ}
    {Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ}
    (hΦ : ∀ᶠ a in l, IsPolarFunction (F.curve (w a) hN (hw a)) (R a) (Φ a)) {Ψ : F.core → ℂ}
    (hlim : ∀ K : Set F.core, IsCompact K → (∀ x ∈ K, (x : C.carrier) ∈ F.testSet (3 / 2)) →
      TendstoUniformlyOn (fun a x => Φ a (F.ofCore (w a) (hw a) x)) Ψ l K)
    {x : F.core} (hx : (x : C.carrier) ∈ F.testSet (3 / 2)) (hne : ∀ᶠ y in 𝓝[≠] x, Ψ y ≠ Ψ x) :
    ∃ y : α → F.core, Tendsto y l (𝓝 x) ∧ ∀ᶠ a in l, Φ a (F.ofCore (w a) (hw a) (y a)) = Ψ x ∧
      ∃ z ∈ connectedComponent (y a), Φ a (F.ofCore (w a) (hw a) z) ≠ Ψ x := by
  have := ChartedSpace.locallyCompactSpace ℂ F.core
  obtain ⟨K, hK, hKt, hKc⟩ := local_compact_nhds
    (((F.isOpen_testSet (by norm_num)).preimage continuous_subtype_val).mem_nhds hx)
  have hG : ∀ᶠ a in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)
      (fun y => Φ a (F.ofCore (w a) (hw a) y)) K := hΦ.mono fun a ha y hy =>
    ((ha.mdifferentiableAt _ fun i h => F.ofCore_notMem_special (hw a) hN (hKt hy) y.2
      (Or.inr ⟨i, h⟩)).comp y (((F.isLocalDiffeomorph_ofCore_ofPiece (w a)
        (hw a)).1.contMDiff.mdifferentiable (by simp)) y)).mdifferentiableWithinAt
  have hK' := hlim K hKc hKt
  exact exists_tendsto_eq hK hG
    (hK'.continuousOn (hG.mono fun a h => h.continuousOn).frequently) hK' hne tendsto_const_nhds

namespace FixedMaps.StableMap

variable {g n d : ℕ} {q : Fin 3 → OnePoint ℂ}

section Marked

variable {C : StableNodalCurve g (n + 3 * d)}

/-- **A map with marked fibres is a stable map.** -/
theorem IsFibreMap.exists_isFibreCurve {φ : C.carrier → OnePoint ℂ} (hq : Injective q)
    (h : IsFibreMap C q φ) : ∃ f : StableMap g n d, IsFibreCurve f q C := by
  obtain ⟨A, hA, -⟩ := exists_gl_smul_eq hq
  exact exists_isFibreCurve_of_order C h.mdifferentiable h.node_eq h.preimage_eq hA fun j =>
    (h.gl_smul A).order_eq_neg_one (i := 0) hA
      ((congrArg (A • ·) ((h.preimage_eq 0).ge (mem_range_self j))).trans hA)

/-- **A function with simple poles is a map with marked fibres** if its poles are the marked points
of the first fibre and the marked points of the other fibres lie over the points `q i`, on
components where the function is not constant. -/
theorem exists_isFibreMap_of_hasMarkPoles (hd : 0 < d) (hq : Injective q) (h0 : q 0 = ∞)
    {u : Fin (n + 3 * d) → ℂ} {f : C.carrier → ℂ} (h : HasMarkPoles C (fun _ => 1) u f)
    (hu : ∀ k, u k ≠ 0 ↔ k ∈ range fun j => Fin.natAdd n (finProdFinEquiv (0, j)))
    (hf : ∀ i ≠ 0, ∀ j, f (C.mark (Fin.natAdd n (finProdFinEquiv (i, j)))) = q i ∧
      ∃ z ∈ connectedComponent (C.mark (Fin.natAdd n (finProdFinEquiv (i, j)))), f z ≠ q i) :
    ∃ φ, IsFibreMap C q φ ∧ ∀ x, (∀ k, u k ≠ 0 → C.mark k ≠ x) → φ x = f x := by
  have := C.compactSpace
  have hinj (i : Fin 3) :
      Injective fun j : Fin d => C.mark (Fin.natAdd n (finProdFinEquiv (i, j))) :=
    C.injective_mark.comp ((Fin.natAdd_injective _ _).comp
      (finProdFinEquiv.injective.comp (Prod.mk_right_injective i)))
  obtain ⟨T, hT, hpole, hoff⟩ := h.exists_sphereMap
  have hinf : T ⁻¹' {∞} = range fun j => C.mark (Fin.natAdd n (finProdFinEquiv (0, j))) := by
    refine Subset.antisymm (fun x hx => ?_)
      (range_subset_iff.2 fun j => hpole _ ((hu _).2 ⟨j, rfl⟩))
    by_contra hx'
    refine coe_ne_infty (f x) ((hoff x ?_).symm.trans hx)
    rintro k hk rfl
    obtain ⟨j, rfl⟩ := (hu k).1 hk
    exact hx' ⟨j, rfl⟩
  have hfin := RiemannSurfaceFibre.finite_ncard_preimage_ne hT (q := ∞) fun x hx => by
    obtain ⟨j, rfl⟩ := hinf.le hx
    refine exists_injOn_of_order_coordinate hx (Eq.trans (meromorphicOrderAt_congr ?_)
      (h.order_mark _ ((hu _).2 ⟨j, rfl⟩)))
    filter_upwards [(tendsto_chartAt_symm_punctured _).eventually
      (eventually_ne_mark_and_ne_node C _)] with ζ hζ
    rw [comp_apply, hoff _ fun i _ => hζ.1 i]
    rfl
  rw [hinf, ← Nat.card_coe_set_eq (range _), Nat.card_range_of_injective (hinj 0), Nat.card_fin]
    at hfin
  have hnode (k) : T (C.node k).1 = T (C.node k).2 :=
    (hoff _ fun i _ => C.mark_ne_branch i (k, false)).trans ((congrArg _ (h.node_eq k)).trans
      (hoff _ fun i _ => C.mark_ne_branch i (k, true)).symm)
  refine ⟨T, ⟨hT, hnode, hfin, fun i => ?_⟩, hoff⟩
  obtain rfl | hi := eq_or_ne i 0
  · rwa [h0]
  refine preimage_eq_range C hT hnode hd.ne' hfin (h0 ▸ hq.ne hi) (hinj i)
    (fun j => mark_notMem_branchSet C _) fun j => ?_
  obtain ⟨h1, z, hz, hne⟩ := hf i hi j
  have hx := (hoff _ fun l hl h => by
    obtain ⟨j', rfl⟩ := (hu l).1 hl
    exact hi (congrArg Prod.fst (finProdFinEquiv.injective (Fin.natAdd_injective _ _
      (C.injective_mark h)))).symm).trans h1
  refine ⟨hx, z, hz, fun h => hne ((hoff z ?_).symm.trans (h.trans hx))⟩
  rintro l hl rfl
  exact hq.ne hi.symm (h0.trans ((hpole l hl).symm.trans (h.trans hx)))

end Marked

/-- Without other marked points the first `d` ones belong to the first fibre, the next `d` to the
second one and the last `d` to the third one. -/
theorem mem_range_natAdd_iff {i : Fin 3} {k : Fin (0 + 3 * d)} :
    k ∈ (range fun j : Fin d => Fin.natAdd 0 (finProdFinEquiv (i, j))) ↔
      d * i ≤ k ∧ (k : ℕ) < d * i + d := by
  constructor
  · rintro ⟨j, rfl⟩
    have := j.2
    simp only [Fin.val_natAdd, finProdFinEquiv_apply_val]
    omega
  · exact fun ⟨h1, h2⟩ => ⟨⟨k - d * i, by omega⟩, Fin.ext (by
      simp only [Fin.val_natAdd, finProdFinEquiv_apply_val]
      omega)⟩

section Nearby

variable {C : StableNodalCurve 0 (0 + 3 * d)} {D : StableNodalCurve 0 (2 * d + 1)}
  {F : CoverDiscs D} {α : Type*} {l : Filter α} {w : α → Param F.crit D.nodes (2 * d + 1)}
  {hw : ∀ a, ‖w a‖ < 1 / 8} {w₀ : Param F.crit D.nodes (2 * d + 1)} {hw₀ : ‖w₀‖ < 1 / 8}
  {hN : ∃ f P r, F.Normalises f P r} {φ₀ : C.carrier → OnePoint ℂ}
  {E : RiemannSurface.Biholomorph (F.curve w₀ hN hw₀).carrier C.carrier}

/-- **Functions on nearby curves** with zeros and poles at marked points: let the first `2 * d + 1`
marked points of a curve with marked fibres be those of a model curve.  On the model curves near it
there are functions near the given one with simple poles at the first `d` marked points and the same
values at the other ones. -/
theorem IsFibreMap.exists_tendsto_function (hd : 0 < d) (hwl : Tendsto w l (𝓝 w₀))
    (h₀ : IsFibreMap C standardTriple φ₀)
    (he : Sym2.map E.toEquiv '' (F.curve w₀ hN hw₀).nodePairs = C.nodePairs)
    (hm : ∀ i, E.toEquiv ((F.curve w₀ hN hw₀).mark i) =
      C.mark (Fin.castLE (by omega : 2 * d + 1 ≤ 0 + 3 * d) i)) :
    ∃ (s : α → Fin (2 * d + 1) → ℂ) (Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ),
      (∀ K : Set F.core, IsCompact K → (∀ i, markCore F w₀ hw₀ i ∉ K) →
        TendstoUniformlyOn (fun a x => Φ a (F.ofCore (w a) (hw a) x))
          (fun x => coordinate (φ₀ (E.toEquiv (F.ofCore w₀ hw₀ x)))) l K) ∧
      ∀ᶠ a in l, IsPolarFunction (F.curve (w a) hN (hw a))
          (fun i P => s a i / (markCoord F (w a) (hw a) i P - (w a).2.2 i)) (Φ a) ∧
        ∀ i : Fin (2 * d + 1), (s a i = 0 ↔ d ≤ i) ∧ (d ≤ i → Φ a (F.markPoint (w a) (hw a) i) =
          coordinate (φ₀ (C.mark (Fin.castLE (by omega : 2 * d + 1 ≤ 0 + 3 * d) i)))) := by
  set σ : Fin (2 * d + 1) → Fin (0 + 3 * d) := Fin.castLE (by omega)
  set S : Set (Fin (2 * d + 1)) := {i | (i : ℕ) < d}
  have hinf (k : Fin (0 + 3 * d)) : φ₀ (C.mark k) = ∞ ↔ (k : ℕ) < d :=
    ((h₀.apply_mark_eq_iff (i := 0)).trans mem_range_natAdd_iff).trans (by simp)
  have hpoles : E.toEquiv '' ((F.curve w₀ hN hw₀).mark '' S) = C.mark '' {k | (k : ℕ) < d} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨σ i, hi, (hm i).symm⟩
    · rintro _ ⟨k, hk, rfl⟩
      have hk : (k : ℕ) < d := hk
      exact ⟨_, ⟨⟨k, by omega⟩, hk, rfl⟩, hm _⟩
  -- the function on the limit
  obtain ⟨s₀, Φ₀, hs₀, hΦ₀, hp₀⟩ := ((h₀.hasMarkPoles (i := 0) rfl
    (u := fun k => if (k : ℕ) < d then 1 else 0) fun k => by simp [hinf]).comp_biholomorph he
      (v := fun i => if (i : ℕ) < d then 1 else 0) (by simpa using hpoles)).exists_simple_polarPart
  have hs₀' (i) : s₀ i = 0 ↔ i ∉ S := (hs₀ i).trans (by simp [S])
  -- there are no others
  have hU (b : Fin (2 * d + 1) → ℂ) (G : F.Carrier w₀ hw₀ → ℂ) (hb : ∀ i ∉ S, b i = 0)
      (hG : IsPolarFunction (F.curve w₀ hN hw₀)
        (fun i P => b i / (markCoord F w₀ hw₀ i P - w₀.2.2 i)) G)
      (hGS : ∀ i ∈ S, G (F.markPoint w₀ hw₀ ⟨min (d + i) (2 * d), by omega⟩) =
        G (F.markPoint w₀ hw₀ (Fin.last (2 * d)))) : b = 0 := by
    have hG' := hG.add_const (-G (F.markPoint w₀ hw₀ (Fin.last (2 * d))))
    set G' : F.Carrier w₀ hw₀ → ℂ := fun P => G P + -G (F.markPoint w₀ hw₀ (Fin.last (2 * d)))
    have hsymm (i) : (biholSymm E).toEquiv (C.mark (σ i)) = F.markPoint w₀ hw₀ i :=
      E.toEquiv.symm_apply_eq.2 (hm i).symm
    have h1 := (hasMarkPoles_of_simple_polarPart (s := b)
      (by simpa [polarPart, taylorCoord] using hG')).comp_biholomorph (image_map_biholSymm he)
        (v := fun k => if h : (k : ℕ) < 2 * d + 1 then b ⟨k, h⟩ else 0) (by
          refine Subset.antisymm ?_ ?_
          · rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
            by_cases h : (k : ℕ) < 2 * d + 1
            · exact ⟨⟨k, h⟩, fun h0 => hk ((dif_pos h).trans h0), (hsymm ⟨k, h⟩).symm⟩
            · exact absurd (dif_neg h) hk
          · rintro _ ⟨i, hi, rfl⟩
            exact ⟨_, ⟨σ i, fun h0 => hi ((dif_pos i.2).symm.trans h0), rfl⟩, hsymm i⟩)
    obtain ⟨c, hc⟩ := h₀.exists_eq_mul (i := 0) (j := 1) rfl (by simp [standardTriple]) h1
      (fun k hk => (hinf k).2 (by
        by_contra hkd
        refine hk ?_
        split_ifs with h
        exacts [hb _ hkd, rfl])) fun x hx => by
        obtain ⟨j, rfl⟩ := (h₀.preimage_eq 1).le hx
        have hj := j.2
        have h2 : Fin.natAdd 0 (finProdFinEquiv (1, j)) = σ ⟨min (d + j) (2 * d), by omega⟩ :=
          Fin.ext (by
            simp only [Fin.val_natAdd, finProdFinEquiv_apply_val, σ, Fin.val_castLE, Fin.val_one]
            omega)
        exact (congrArg G' ((congrArg (fun k => (biholSymm E).toEquiv (C.mark k)) h2).trans
          (hsymm _))).trans (add_neg_eq_zero.2 (hGS ⟨j, by omega⟩ hj))
    have h2 : φ₀ (C.mark (σ (Fin.last (2 * d)))) = ((1 : ℂ) : OnePoint ℂ) :=
      (h₀.apply_mark_eq_iff (i := 2)).2 (mem_range_natAdd_iff.2 (by
        rw [show ((2 : Fin 3) : ℕ) = 2 from rfl, Fin.val_castLE, Fin.val_last]
        omega))
    have h3 := hc (C.mark (σ (Fin.last (2 * d)))) (h2 ▸ coe_ne_infty 1)
    rw [comp_apply, hsymm, h2] at h3
    obtain rfl : c = 0 := by simpa [G', standardTriple, coordinate_coe] using h3.symm
    refine funext fun i => (eq_mul_of_isPolarFunction hG' hG' (c := 0) (fun P hP => ?_) i).trans
      (zero_mul _)
    have h6 := hc (E.toEquiv P) fun h => by
      obtain ⟨j, hj⟩ := (h₀.preimage_eq 0).le h
      obtain ⟨_, ⟨i, -, rfl⟩, hi⟩ := hpoles.ge ⟨_, (hinf _).1 ((congrArg φ₀ hj).trans h), rfl⟩
      exact hP i (E.toEquiv.injective (hi.trans hj))
    rw [comp_apply, zero_mul, show (biholSymm E).toEquiv (E.toEquiv P) = P from
      E.toEquiv.symm_apply_apply P] at h6
    exact h6.trans (zero_mul _).symm
  obtain ⟨s, Φ, hs, hunif, hp, hev⟩ := exists_tendsto_simple_poles hwl (hw := hw)
    (fun i hi => (hs₀' i).2 hi) (by simpa [polarPart, taylorCoord] using hp₀) hU
  refine ⟨s, Φ, fun K hK hKm => (hunif K hK hKm).congr_right fun x hx => ?_, ?_⟩
  · exact hΦ₀ _ fun i _ h => hKm i
      (((F.model w₀ hw₀).inl_injective h : markCore F w₀ hw₀ i = x) ▸ hx)
  have hsne : ∀ᶠ a in l, ∀ i ∈ S, s a i ≠ 0 := eventually_all.2 fun i => by
    by_cases hi : i ∈ S
    · exact ((hs i).eventually_ne ((hs₀' i).not.2 (not_not.2 hi))).mono fun a h _ => h
    · exact .of_forall fun a h => absurd h hi
  filter_upwards [hev, hsne] with a ⟨h1, h2, h3⟩ h4
  refine ⟨hp a, fun i => ⟨⟨fun h => not_lt.1 fun hi => h4 i hi h, fun h => h1 i (not_lt.2 h)⟩,
    fun hi => ?_⟩⟩
  rw [← hm i]
  refine Eq.trans ?_ (hΦ₀ (F.markPoint w₀ hw₀ i) fun k hk h => ?_)
  · obtain h | h := (Nat.lt_succ_iff.1 i.2).lt_or_eq
    · have hj : (⟨i - d, by omega⟩ : Fin (2 * d + 1)) ∈ S := show i.1 - d < d by omega
      rw [show i = ⟨min (d + (i - d)) (2 * d), by omega⟩ from Fin.ext (by simp only; omega)]
      exact h3 _ hj
    · obtain rfl : i = Fin.last (2 * d) := Fin.ext h
      exact h2
  · rw [markPoint_injective hw₀ h] at hk
    exact hk (if_neg (not_lt.2 hi))

/-- **Functions on nearby curves with all marked points**: the functions of
`IsFibreMap.exists_tendsto_function` take the values of the given one at the marked points of the
curve also at points near the remaining ones, and they are not constant on the components. -/
theorem IsFibreMap.exists_tendsto_marks [l.NeBot] (hd : 0 < d) (hwl : Tendsto w l (𝓝 w₀))
    (h₀ : IsFibreMap C standardTriple φ₀)
    (he : Sym2.map E.toEquiv '' (F.curve w₀ hN hw₀).nodePairs = C.nodePairs)
    (hm : ∀ i, E.toEquiv ((F.curve w₀ hN hw₀).mark i) =
      C.mark (Fin.castLE (by omega : 2 * d + 1 ≤ 0 + 3 * d) i))
    {x : Fin (0 + 3 * d) → F.core} (hx : ∀ k, E.toEquiv (F.ofCore w₀ hw₀ (x k)) = C.mark k)
    (hxt : ∀ k : Fin (0 + 3 * d), 2 * d < k → (x k : D.carrier) ∈ F.testSet (3 / 2)) :
    ∃ (s : α → Fin (2 * d + 1) → ℂ) (Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ)
      (y : Fin (0 + 3 * d) → α → F.core), (∀ k, Tendsto (y k) l (𝓝 (x k))) ∧
      (∀ i a, y (Fin.castLE (by omega : 2 * d + 1 ≤ 0 + 3 * d) i) a = markCore F (w a) (hw a) i) ∧
      ∀ᶠ a in l, IsPolarFunction (F.curve (w a) hN (hw a))
          (fun i P => s a i / (markCoord F (w a) (hw a) i P - (w a).2.2 i)) (Φ a) ∧
        (∀ i : Fin (2 * d + 1), s a i = 0 ↔ d ≤ i) ∧ ∀ k : Fin (0 + 3 * d), d ≤ k →
          Φ a (F.ofCore (w a) (hw a) (y k a)) = coordinate (φ₀ (C.mark k)) ∧
            ∃ z ∈ connectedComponent (y k a),
              Φ a (F.ofCore (w a) (hw a) z) ≠ coordinate (φ₀ (C.mark k)) := by
  have := ChartedSpace.locallyConnectedSpace ℂ F.core
  obtain ⟨s, Φ, hunif, hev⟩ := h₀.exists_tendsto_function hd (hw := hw) hwl he hm
  -- the limit takes the values `standardTriple i` at finitely many points
  have hfin : {z : F.core |
      ∃ i, φ₀ (E.toEquiv (F.ofCore w₀ hw₀ z)) = standardTriple i}.Finite := by
    rw [ofPred_exists]
    exact finite_iUnion fun i => (h₀.finite_preimage i).preimage
      (E.toEquiv.injective.comp (F.model w₀ hw₀).inl_injective).injOn
  have hne {k : Fin (0 + 3 * d)} (hk : d ≤ k) {z : F.core}
      (hz : ¬∃ i, φ₀ (E.toEquiv (F.ofCore w₀ hw₀ z)) = standardTriple i) :
      coordinate (φ₀ (E.toEquiv (F.ofCore w₀ hw₀ z))) ≠ coordinate (φ₀ (C.mark k)) := fun h => by
    obtain ⟨i, hi⟩ := h₀.exists_apply_mark k
    refine hz ⟨i, ?_⟩
    rw [← hi, ← coe_coordinate fun h => hz ⟨0, h⟩, h, coe_coordinate]
    exact (h₀.apply_mark_eq_iff (i := 0)).not.2 (mem_range_natAdd_iff.not.2 fun h =>
      absurd h.2 (by simpa using hk))
  have key (k : Fin (0 + 3 * d)) : ∃ y : α → F.core, Tendsto y l (𝓝 (x k)) ∧
      (∀ (h : (k : ℕ) < 2 * d + 1) (a), y a = markCore F (w a) (hw a) ⟨k, h⟩) ∧
      ∀ᶠ a in l, d ≤ k → Φ a (F.ofCore (w a) (hw a) (y a)) = coordinate (φ₀ (C.mark k)) ∧
        ∃ z ∈ connectedComponent (y a),
          Φ a (F.ofCore (w a) (hw a) z) ≠ coordinate (φ₀ (C.mark k)) := by
    by_cases h : (k : ℕ) < 2 * d + 1
    · have hxk : markCore F w₀ hw₀ ⟨k, h⟩ = x k :=
        (F.model w₀ hw₀).inl_injective (E.toEquiv.injective ((hm ⟨k, h⟩).trans (hx k).symm))
      have hy := tendsto_markCore (hw := hw) (hw₀ := hw₀) hwl ⟨k, h⟩
      rw [hxk] at hy
      obtain ⟨z, hz, hzS⟩ := exists_mem_connectedComponent_notMem hfin (x k)
      have h1 := (hunif {z} isCompact_singleton fun j hj => by
        obtain ⟨i, hi⟩ := h₀.exists_apply_mark (Fin.castLE (by omega) j)
        rw [← hm] at hi
        exact hzS ⟨i, mem_singleton_iff.1 hj ▸ hi⟩).tendsto_at (mem_singleton z)
      refine ⟨_, hy, fun _ _ => rfl, ?_⟩
      by_cases hk : d ≤ k
      · filter_upwards [hev, h1.eventually_ne (hne hk hzS), hy.eventually_mem
          (isOpen_connectedComponent.mem_nhds mem_connectedComponent)] with a h2 h3 h4 _
        exact ⟨(h2.2 ⟨k, h⟩).2 hk, z, connectedComponent_eq h4 ▸ hz, h3⟩
      · exact .of_forall fun a h => absurd h hk
    · have h1 : coordinate (φ₀ (E.toEquiv (F.ofCore w₀ hw₀ (x k)))) =
          coordinate (φ₀ (C.mark k)) := congrArg (fun P => coordinate (φ₀ P)) (hx k)
      obtain ⟨y, hy, hya⟩ := exists_tendsto_ofCore_eq (hev.mono fun a h => h.1)
        (fun K hK hKt => hunif K hK fun i hi => hKt _ hi (.inr i)
          ⟨_, mem_closedBall_zero_iff.2 ((Param.norm_mark_lt hw₀ i).le.trans (by norm_num)), rfl⟩)
        (hxt k (by omega)) (by
          filter_upwards [nhdsNE_of_nhdsNE_sdiff_finite univ_mem hfin] with z hz
          rw [h1]
          exact hne (by omega) hz.2)
      rw [h1] at hya
      exact ⟨y, hy, fun h' => absurd h' h, hya.mono fun a h _ => h⟩
  choose y hy hym hyΦ using key
  refine ⟨s, Φ, y, hy, fun i a => hym _ i.2 a, ?_⟩
  filter_upwards [hev, eventually_all.2 hyΦ] with a h1 h2
  exact ⟨h1.1, fun i => (h1.2 i).1, h2⟩

end Nearby

variable {C : StableNodalCurve 0 (0 + 3 * d)} {D : StableNodalCurve 0 (2 * d + 1)}

/-- **Curves near one with marked fibres have marked fibres**: every curve near the curve `D` with
the first `2 * d + 1` marked points is such a curve for a curve with marked fibres near the given
one. -/
theorem IsFibreMap.eventually_exists_keepsMarks {φ₀ : C.carrier → OnePoint ℂ} (hd : 0 < d)
    (h₀ : IsFibreMap C standardTriple φ₀)
    (hD : KeepsMarks C (Fin.castLE (by omega : 2 * d + 1 ≤ 0 + 3 * d)) D)
    {O : Set (StableNodalCurve.Moduli 0 (0 + 3 * d))} (hO : O ∈ 𝓝 (.mk C)) :
    ∀ᶠ x in 𝓝 (StableNodalCurve.Moduli.mk D), ∃ C₁ φ₁ D₁, IsFibreMap C₁ standardTriple φ₁ ∧
      .mk C₁ ∈ O ∧ KeepsMarks C₁ (Fin.castLE (by omega : 2 * d + 1 ≤ 0 + 3 * d)) D₁ ∧
        .mk D₁ = x := by
  obtain ⟨k, hk⟩ : ∃ k, 0 + 3 * d = 2 * d + 1 + k := ⟨d - 1, by omega⟩
  obtain ⟨e, he, hm⟩ := hD
  obtain ⟨hx, hs, hCx⟩ := exists_keepsMarks_addMarks he hk hm
  -- model curves with the other marked points off the discs
  obtain ⟨F, f₀, P, r, hF, hf0, hmany, hxF⟩ := exists_coverDiscs_off D
    (2 * Module.finrank ℂ (RiemannSurface.holomorphicOneForms D.carrier) + 1 + 2 * D.nodes)
    (finite_range _) (disjoint_left.2 (forall_mem_range.2 hs))
  have hN : ∃ f P r, F.Normalises f P r := ⟨f₀, P, r, hF⟩
  have hxt (j) : e.toEquiv.symm (C.mark (Fin.cast hk.symm (Fin.natAdd (2 * d + 1) j))) ∈
      F.testSet (3 / 2) := fun s h => hxF _ ⟨j, rfl⟩ s
    (image_mono (Metric.closedBall_subset_closedBall (by norm_num)) h)
  have hcast (l : Fin (0 + 3 * d)) (hl : 2 * d < l) :
      ∃ j : Fin k, Fin.cast hk.symm (Fin.natAdd (2 * d + 1) j) = l :=
    ⟨⟨l - (2 * d + 1), by omega⟩, Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd]; omega)⟩
  have hxc (l) : e.toEquiv.symm (C.mark l) ∈ F.core := by
    by_cases h : (l : ℕ) < 2 * d + 1
    · exact ((e.toEquiv.symm_apply_eq.2 (hm ⟨l, h⟩).symm).trans (F.coord_mark _).symm) ▸
        (markCore F 0 F.norm_zero_lt ⟨l, h⟩).2
    · obtain ⟨j, rfl⟩ := hcast l (by omega)
      exact F.testSet_subset_core (by norm_num) (hxt j)
  obtain ⟨ψ, hψ, hψ'⟩ := (isModelCurve_curve hN F.norm_zero_lt).exists_nodalIso F.isModelCurve_base
  -- the nearby curves are model curves, with functions and points near the other marked points
  obtain ⟨w, hw, hlim, hiso⟩ := exists_tendsto_param_of_normalises hF hf0 hmany
    (l := 𝓝 (StableNodalCurve.Moduli.mk D)) (D := fun a => a.out)
    (tendsto_id.congr fun a => (Quot.out_eq a).symm)
  obtain ⟨s, Φ, y, hy, hym, hev⟩ := h₀.exists_tendsto_marks hd (hw := hw) hlim
    (E := biholTrans ψ e) (by
      rw [← he, ← hψ.1, ← image_comp]
      exact image_congr' fun z => by induction z; rfl)
    (fun i => (congrArg e.toEquiv (hψ.2 i).symm).trans (hm i)) (x := fun l => ⟨_, hxc l⟩)
    (fun l => (congrArg e.toEquiv ((hψ' _).trans (F.baseHomeomorph_ofCore _))).trans
      (e.toEquiv.apply_symm_apply _)) fun l hl => by
      obtain ⟨j, rfl⟩ := hcast l hl
      exact hxt j
  -- the curves with all these marked points
  have hD' : ∀ᶠ a in 𝓝 (StableNodalCurve.Moduli.mk D), ∃ D' : StableNodalCurve 0 (2 * d + 1 + k),
      ∃ hy hs, D' = (F.curve (w a) hN (hw a)).addMarks (fun j => F.ofCore (w a) (hw a)
        (y (Fin.cast hk.symm (Fin.natAdd (2 * d + 1) j)) a)) hy hs := by
    filter_upwards [eventually_injective_of_tendsto (fun j j' h => hx (congrArg Subtype.val h))
      fun j => hy (Fin.cast hk.symm (Fin.natAdd (2 * d + 1) j)),
      eventually_all.2 fun j => (hy (Fin.cast hk.symm (Fin.natAdd (2 * d + 1) j))).eventually_mem
        (((F.isOpen_testSet (by norm_num)).preimage continuous_subtype_val).mem_nhds (hxt j))]
      with a h1 h2
    exact ⟨_, (F.model (w a) (hw a)).inl_injective.comp h1,
      fun j => F.ofCore_notMem_special (hw a) hN (h2 j) (y _ a).2, rfl⟩
  have : Nonempty (StableNodalCurve 0 (2 * d + 1 + k)) := ⟨D.addMarks _ hx hs⟩
  obtain ⟨D', hD'⟩ := Filter.skolem.1 hD'
  choose c hc using exists_keepsMarks_cast (g := 0) hk
  have hlimC : Tendsto (fun a => StableNodalCurve.Moduli.mk (c (D' a))) (𝓝 (.mk D)) (𝓝 (.mk C)) :=
    tendsto_mk_of_keepsMarks (Fin.cast_injective hk) (.of_forall fun a => hc (D' a)) hCx
      (F.tendsto_mk_addMarks hN hw hlim hx hs hxt
        (fun j => (continuous_subtype_val.tendsto _).comp (hy _))
          (hD'.mono fun a ⟨h1, h2, h⟩ => ⟨h1, h2, mk_eq_mk_iff.1 (congrArg _ h.symm)⟩))
  filter_upwards [hlimC.eventually_mem hO, hD', hev, hiso] with a haO ⟨hya, hsa, hDa⟩
    ⟨hp, hs, hΦ⟩ hai
  have hca := hc (D' a)
  generalize c (D' a) = C₁ at haO hca
  rw [hDa] at hca
  obtain ⟨e₁, he₁, hm₁⟩ := hca
  have hmark (l) : e₁.toEquiv (C₁.mark l) = F.ofCore (w a) (hw a) (y l a) := by
    by_cases h : (l : ℕ) < 2 * d + 1
    · exact ((hm₁ l).trans ((F.curve (w a) hN (hw a)).mark_addMarks_castAdd _ hya hsa ⟨l, h⟩)).trans
        (congrArg (F.ofCore (w a) (hw a)) (hym ⟨l, h⟩ a).symm)
    · obtain ⟨j, rfl⟩ := hcast l (by omega)
      exact (hm₁ _).trans ((F.curve (w a) hN (hw a)).mark_addMarks_natAdd _ hya hsa j)
  have hold (i : Fin (2 * d + 1)) : e₁.toEquiv (C₁.mark (Fin.castLE (by omega) i)) =
      (F.curve (w a) hN (hw a)).mark i :=
    (hmark _).trans (congrArg (F.ofCore (w a) (hw a)) (hym i a))
  have hcont : Continuous fun z : F.core => e₁.toEquiv.symm (F.ofCore (w a) (hw a) z) :=
    (biholHomeomorph e₁).symm.continuous.comp
      (F.model (w a) (hw a)).isOpenEmbedding_inl.continuous
  obtain ⟨φ₁, hφ₁, -⟩ := exists_isFibreMap_of_hasMarkPoles (C := C₁) hd injective_standardTriple rfl
    (HasMarkPoles.comp_biholomorph (D := F.curve (w a) hN (hw a)) (e := e₁) he₁
      (v := fun k => if (k : ℕ) < d then 1 else 0) (by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
          have hl : (l : ℕ) < d := by simpa using hl
          exact ⟨⟨l, by omega⟩, (hs _).not.2 (not_le.2 hl), (hold ⟨l, by omega⟩).symm⟩
        · rintro _ ⟨i, hi, rfl⟩
          have hi : (i : ℕ) < d := not_le.1 ((hs i).not.1 hi)
          exact ⟨_, ⟨Fin.castLE (by omega) i, by simpa using hi, rfl⟩, hold i⟩)
      (hasMarkPoles_of_simple_polarPart (by simpa [polarPart, taylorCoord] using hp)))
    (fun l => Iff.trans (by simp) (mem_range_natAdd_iff (i := 0)).symm) fun i hi j => by
      have hne : standardTriple i ≠ ∞ := injective_standardTriple.ne hi
      obtain ⟨h1, z, hz, h2⟩ := hΦ (Fin.natAdd 0 (finProdFinEquiv (i, j))) (by
        rw [Fin.val_natAdd, zero_add, finProdFinEquiv_apply_val]
        exact le_add_left (Nat.le_mul_of_pos_right d (Fin.pos_iff_ne_zero.2 hi)))
      have h3 := hcont.image_connectedComponent_subset _ ⟨z, hz, rfl⟩
      rw [← hmark, (h₀.preimage_eq i).ge (mem_range_self j)] at h1
      rw [(h₀.preimage_eq i).ge (mem_range_self j)] at h2
      rw [← hmark, Equiv.symm_apply_apply] at h3
      exact ⟨(congrArg _ h1).trans (coe_coordinate hne), _, h3, fun h =>
        h2 ((congrArg (Φ a) (e₁.toEquiv.apply_symm_apply _)).symm.trans
          ((coordinate_coe _).symm.trans (congrArg coordinate h)))⟩
  exact ⟨C₁, φ₁, F.curve (w a) hN (hw a), hφ₁, haO, ⟨biholSymm e₁, image_map_biholSymm he₁,
    fun i => e₁.toEquiv.symm_apply_eq.2 (hold i).symm⟩, (mk_eq_mk_iff.2 hai).trans (Quot.out_eq a)⟩

/-- **Stable maps near one of genus zero**: let `C` be a domain of the stable map `f` with its
marked fibres.  Every stable curve near the one with the first `2 * d + 1` marked points of `C` is
the curve with these points of the domain of a stable map, with marked fibres near `C`. -/
theorem IsFibreCurve.eventually_exists_keepsMarks {f : StableMap 0 0 d} (hd : 0 < d)
    (hq : Injective q) (hC : IsFibreCurve f q C)
    (hD : KeepsMarks C (Fin.castLE (by omega : 2 * d + 1 ≤ 0 + 3 * d)) D)
    {O : Set (StableNodalCurve.Moduli 0 (0 + 3 * d))} (hO : O ∈ 𝓝 (.mk C)) :
    ∀ᶠ x in 𝓝 (StableNodalCurve.Moduli.mk D), ∃ f₁ C₁ D₁, IsFibreCurve f₁ q C₁ ∧ .mk C₁ ∈ O ∧
      KeepsMarks C₁ (Fin.castLE (by omega : 2 * d + 1 ≤ 0 + 3 * d)) D₁ ∧ .mk D₁ = x := by
  obtain ⟨A, hA0, hA1, hA2⟩ := exists_gl_smul_eq hq
  have hA : A • q = standardTriple := by
    funext i
    fin_cases i
    exacts [hA0, hA1, hA2]
  obtain ⟨e, -, -, h⟩ := hC.exists_isFibreMap
  have h₀ := h.gl_smul A
  rw [hA] at h₀
  filter_upwards [h₀.eventually_exists_keepsMarks hd hD hO] with x ⟨C₁, φ₁, D₁, h1, h2⟩
  have h3 := h1.gl_smul A⁻¹
  rw [← hA, inv_smul_smul] at h3
  obtain ⟨f₁, hf₁⟩ := h3.exists_isFibreCurve hq
  exact ⟨f₁, C₁, D₁, hf₁, h2⟩

end FixedMaps.StableMap

end GromovWitten
