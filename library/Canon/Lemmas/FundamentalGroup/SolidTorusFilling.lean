/-
Filling a solid torus: the fundamental group of a space and of the complement of the core of a
tube in it.
-/
import Canon.Lemmas.Manifold3.SurgeryGroup

/-!
# Filling a solid torus

Let `ν : ℝ × ℂ → M` be a *tube map* in a topological space `M`: a continuous open map that has
period `2π` in the first variable and is otherwise injective.  Its image is a plane bundle over
the circle, an open solid torus with a collar, whose core is the circle `s ↦ ν (s, 0)`.  Suppose
that the core is closed and that its complement `U` is path-connected.  The Seifert-van Kampen
theorem for the cover of `M` by `U` and the image of `ν` shows that the fundamental group of `M`
is that of `U` with the meridian `s ↦ ν (0, e^{2πis})` killed:

* `FundamentalGroup.map_subtypeVal_surjective_of_tube`: every loop of `M` can be pushed off the
  core;
* `FundamentalGroup.exists_monoidHom_comp_map_eq_of_tube`: a homomorphism from the fundamental
  group of `U` that is trivial on the meridian extends to the fundamental group of `M`.

These are the statements `Knot.Tube.map_subtypeVal_surjective` and
`Knot.Tube.exists_monoidHom_comp_map_eq` for tubes in a space without a smooth structure, such
as the preimage of a tube in a branched covering space; the proofs are the same, and use only
the four properties of a tube map.
-/

open Set unitInterval

namespace FundamentalGroup

variable {M : Type*} [TopologicalSpace M]

/-- A tube map in a topological space: a continuous open map of `ℝ × ℂ` that has period `2π` in
the first variable and is otherwise injective.  Its image is an open solid torus, with core the
image of `ℝ × {0}`. -/
structure IsTubeMap (ν : ℝ × ℂ → M) : Prop where
  /-- A tube map is continuous. -/
  continuous : Continuous ν
  /-- A tube map is open. -/
  isOpenMap : IsOpenMap ν
  /-- A tube map has period `2π` in the first variable. -/
  periodic : ∀ s w, ν (s + 2 * Real.pi, w) = ν (s, w)
  /-- Distinct points of the solid torus have distinct images. -/
  injective : ∀ s s' w w', ν (s, w) = ν (s', w') →
    w = w' ∧ ∃ k : ℤ, s - s' = k * (2 * Real.pi)

namespace IsTubeMap

variable {ν : ℝ × ℂ → M}

/-- A tube map is unchanged when the circle coordinate is shifted by an integer multiple of
`2π`. -/
theorem apply_add_int_mul (h : IsTubeMap ν) (s : ℝ) (k : ℤ) (w : ℂ) :
    ν (s + k * (2 * Real.pi), w) = ν (s, w) := by
  have hp : Function.Periodic (fun s => ν (s, w)) (2 * Real.pi) := fun s => h.periodic s w
  exact hp.int_mul k s

/-- A point of the solid torus with non-zero disc coordinate is off the core. -/
theorem apply_mem_compl_core (h : IsTubeMap ν) (s : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ν (s, w) ∈ (Set.range fun s : ℝ => ν (s, 0))ᶜ := by
  rintro ⟨s', hs'⟩
  exact hw (h.injective _ _ _ _ hs').1.symm

/-- A tube map, as a map onto its image. -/
def rangeMap (ν : ℝ × ℂ → M) (q : ℝ × ℂ) : Set.range ν := ⟨ν q, mem_range_self q⟩

/-- A tube map is an open quotient map onto its image. -/
theorem isOpenQuotientMap_rangeMap (h : IsTubeMap ν) : IsOpenQuotientMap (rangeMap ν) :=
  ⟨fun ⟨_, q, hq⟩ => ⟨q, Subtype.ext hq⟩, h.continuous.subtype_mk _, h.isOpenMap.subtype_mk _⟩

/-- The disc coordinate of a point of the image of a tube map. -/
noncomputable def discCoord (ν : ℝ × ℂ → M) (v : Set.range ν) : ℂ :=
  (Classical.choose v.2).2

/-- The disc coordinate of the point `ν (s, w)` is `w`. -/
theorem discCoord_rangeMap (h : IsTubeMap ν) (q : ℝ × ℂ) :
    discCoord ν (rangeMap ν q) = q.2 :=
  (h.injective (Classical.choose (rangeMap ν q).2).1 q.1 (Classical.choose (rangeMap ν q).2).2
    q.2 (Classical.choose_spec (rangeMap ν q).2)).1

/-- The disc coordinate is continuous on the image of a tube map. -/
theorem continuous_discCoord (h : IsTubeMap ν) : Continuous (discCoord ν) := by
  rw [h.isOpenQuotientMap_rangeMap.isQuotientMap.continuous_iff]
  have h1 : discCoord ν ∘ rangeMap ν = Prod.snd := funext fun q => h.discCoord_rangeMap q
  rw [h1]
  exact continuous_snd

/-- The point with the same circle coordinate as a given point of the image of a tube map, and
with a prescribed disc coordinate. -/
noncomputable def setDisc (ν : ℝ × ℂ → M) (x : Set.range ν × ℂ) : M :=
  ν ((Classical.choose x.1.2).1, x.2)

/-- Prescribing the disc coordinate `w'` at the point `ν (s, w)` gives `ν (s, w')`. -/
theorem setDisc_rangeMap (h : IsTubeMap ν) (q : ℝ × ℂ) (w' : ℂ) :
    setDisc ν (rangeMap ν q, w') = ν (q.1, w') := by
  obtain ⟨k, hk⟩ := (h.injective (Classical.choose (rangeMap ν q).2).1 q.1
    (Classical.choose (rangeMap ν q).2).2 q.2 (Classical.choose_spec (rangeMap ν q).2)).2
  have e : (Classical.choose (rangeMap ν q).2).1 = q.1 + k * (2 * Real.pi) := by linarith
  show ν ((Classical.choose (rangeMap ν q).2).1, w') = ν (q.1, w')
  rw [e, h.apply_add_int_mul]

/-- Prescribing the disc coordinate is continuous. -/
theorem continuous_setDisc (h : IsTubeMap ν) : Continuous (setDisc ν) := by
  have hq : IsOpenQuotientMap (Prod.map (rangeMap ν) (id : ℂ → ℂ)) :=
    h.isOpenQuotientMap_rangeMap.prodMap IsOpenQuotientMap.id
  rw [hq.isQuotientMap.continuous_iff]
  have h1 : setDisc ν ∘ Prod.map (rangeMap ν) (id : ℂ → ℂ) =
      fun x : (ℝ × ℂ) × ℂ => ν (x.1.1, x.2) :=
    funext fun x => h.setDisc_rangeMap x.1 x.2
  rw [h1]
  exact h.continuous.comp (by fun_prop)

/-- Prescribing at a point its own disc coordinate gives the point back. -/
theorem setDisc_discCoord (h : IsTubeMap ν) (v : Set.range ν) :
    setDisc ν (v, discCoord ν v) = v := by
  obtain ⟨q, rfl⟩ := h.isOpenQuotientMap_rangeMap.surjective v
  rw [h.setDisc_rangeMap, h.discCoord_rangeMap]
  rfl

/-- A point of the image of a tube map with non-zero prescribed disc coordinate is off the
core. -/
theorem setDisc_notMem_core (h : IsTubeMap ν) (v : Set.range ν) {w' : ℂ} (hw : w' ≠ 0) :
    setDisc ν (v, w') ∉ Set.range fun s : ℝ => ν (s, 0) := by
  obtain ⟨q, rfl⟩ := h.isOpenQuotientMap_rangeMap.surjective v
  rw [h.setDisc_rangeMap]
  exact h.apply_mem_compl_core _ hw

/-- A point of the image of a tube map that is off the core has non-zero disc coordinate. -/
theorem discCoord_ne_zero (h : IsTubeMap ν) (v : Set.range ν)
    (hv : (v : M) ∉ Set.range fun s : ℝ => ν (s, 0)) : discCoord ν v ≠ 0 := by
  obtain ⟨q, rfl⟩ := h.isOpenQuotientMap_rangeMap.surjective v
  rw [h.discCoord_rangeMap]
  intro h0
  apply hv
  refine ⟨q.1, ?_⟩
  show ν (q.1, 0) = ν q
  rw [← h0]

omit [TopologicalSpace M] in
/-- The complement of the core and the image of a tube map cover the space. -/
theorem compl_core_union_range (ν : ℝ × ℂ → M) :
    (Set.range fun s : ℝ => ν (s, 0))ᶜ ∪ Set.range ν = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : x ∈ Set.range fun s : ℝ => ν (s, 0)
  · obtain ⟨s, rfl⟩ := hx
    exact Or.inr ⟨(s, 0), rfl⟩
  · exact Or.inl hx

/-- The part of the image of a tube map off the core is the image of the points with non-zero
disc coordinate. -/
theorem compl_core_inter_range (h : IsTubeMap ν) :
    (Set.range fun s : ℝ => ν (s, 0))ᶜ ∩ Set.range ν = ν '' {q : ℝ × ℂ | q.2 ≠ 0} := by
  ext x
  constructor
  · rintro ⟨hx, ⟨s, w⟩, rfl⟩
    refine ⟨(s, w), ?_, rfl⟩
    intro h0
    have h0' : w = 0 := h0
    apply hx
    rw [h0']
    exact ⟨s, rfl⟩
  · rintro ⟨⟨s, w⟩, hw, rfl⟩
    exact ⟨h.apply_mem_compl_core s hw, mem_range_self _⟩

/-- The part of the image of a tube map off the core is path-connected. -/
theorem isPathConnected_compl_core_inter_range (h : IsTubeMap ν) :
    IsPathConnected ((Set.range fun s : ℝ => ν (s, 0))ᶜ ∩ Set.range ν) := by
  rw [h.compl_core_inter_range]
  have h0 : IsPathConnected ({0}ᶜ : Set ℂ) :=
    isPathConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0
  have h1 : {q : ℝ × ℂ | q.2 ≠ 0} = (univ : Set ℝ) ×ˢ ({0}ᶜ : Set ℂ) := by
    ext q
    simp
  rw [h1]
  exact (isPathConnected_univ.prod h0).image h.continuous

/-- The map of the plane onto the boundary torus of a tube map, into the complement of the
core: `(u, v) ↦ ν (2πu, e^{2πiv})`. -/
noncomputable def torusMap (h : IsTubeMap ν) (x : ℝ × ℝ) :
    ↥(Set.range fun s : ℝ => ν (s, 0))ᶜ :=
  ⟨ν (2 * Real.pi * x.1, Complex.exp (2 * Real.pi * x.2 * Complex.I)),
    h.apply_mem_compl_core _ (Complex.exp_ne_zero _)⟩

/-- The map of the plane onto the boundary torus is continuous. -/
theorem continuous_torusMap (h : IsTubeMap ν) : Continuous h.torusMap :=
  Continuous.subtype_mk (h.continuous.comp (by fun_prop)) _

/-- The map of the plane onto the boundary torus has period `1` in the first variable. -/
theorem torusMap_add_one_left (h : IsTubeMap ν) (u v : ℝ) :
    h.torusMap (u + 1, v) = h.torusMap (u, v) := by
  apply Subtype.ext
  show ν (2 * Real.pi * (u + 1), _) = ν (2 * Real.pi * u, _)
  rw [mul_add, mul_one, h.periodic]

/-- The map of the plane onto the boundary torus has period `1` in the second variable. -/
theorem torusMap_add_one_right (h : IsTubeMap ν) (u v : ℝ) :
    h.torusMap (u, v + 1) = h.torusMap (u, v) := by
  apply Subtype.ext
  show ν (_, Complex.exp (2 * Real.pi * ((v + 1 : ℝ) : ℂ) * Complex.I)) =
    ν (_, Complex.exp (2 * Real.pi * (v : ℂ) * Complex.I))
  have h' : 2 * (Real.pi : ℂ) * ((v + 1 : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * (v : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h', Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The map of the plane onto the boundary torus sends the origin to `ν (0, 1)`. -/
theorem coe_torusMap_zero (h : IsTubeMap ν) : (h.torusMap (0, 0) : M) = ν (0, 1) := by
  simp [torusMap]

/-- The loop `s ↦ ν (0, e^{2πiqs})` around the core of a tube map, for an integer `q`, as a loop
in the complement of the core based at the point `ν (0, 1)`. -/
noncomputable def meridianLoop (h : IsTubeMap ν) {b : ↥(Set.range fun s : ℝ => ν (s, 0))ᶜ}
    (hb : (b : M) = ν (0, 1)) (q : ℤ) : Path b b :=
  gridLoop h.continuous_torusMap h.torusMap_add_one_left h.torusMap_add_one_right
    (Subtype.ext (h.coe_torusMap_zero.trans hb.symm)) 0 q

/-- The points of the loop `s ↦ ν (0, e^{2πiqs})`. -/
theorem meridianLoop_apply (h : IsTubeMap ν) {b : ↥(Set.range fun s : ℝ => ν (s, 0))ᶜ}
    (hb : (b : M) = ν (0, 1)) (q : ℤ) (s : I) :
    (h.meridianLoop hb q s : M) =
      ν (0, Complex.exp (2 * Real.pi * ((s * q : ℝ) : ℂ) * Complex.I)) := by
  rw [meridianLoop, gridLoop_apply]
  show ν (2 * Real.pi * (0 + s * ((0 : ℤ) : ℝ)),
    Complex.exp (2 * Real.pi * ((0 + s * q : ℝ) : ℂ) * Complex.I)) = _
  rw [zero_add, Int.cast_zero, mul_zero, mul_zero, zero_add]

/-- The base point of a meridian of a tube map is the point `ν (0, 1)`. -/
theorem coe_base_of_meridian {b : ↥(Set.range fun s : ℝ => ν (s, 0))ᶜ} (μ : Path b b)
    (hμ : ∀ s : I, (μ s : M) = ν (0, Complex.exp (2 * Real.pi * s * Complex.I))) :
    (b : M) = ν (0, 1) := by
  have h := hμ 0
  rw [μ.source] at h
  simpa using h

/-- The loop `s ↦ ν (0, e^{2πiqs})` is, in the fundamental group of the complement of the core,
the `q`-th power of a meridian. -/
theorem fromPath_meridianLoop (h : IsTubeMap ν) {b : ↥(Set.range fun s : ℝ => ν (s, 0))ᶜ}
    (hb : (b : M) = ν (0, 1)) (μ : Path b b)
    (hμ : ∀ s : I, (μ s : M) = ν (0, Complex.exp (2 * Real.pi * s * Complex.I))) (q : ℤ) :
    fromPath (Path.Homotopic.Quotient.mk (h.meridianLoop hb q)) =
      fromPath (Path.Homotopic.Quotient.mk μ) ^ q := by
  have hμ1 : μ = h.meridianLoop hb 1 := by
    ext t
    rw [meridianLoop_apply, hμ]
    simp
  rw [hμ1]
  have h' := gridLoop_eq_zpow_mul_zpow h.continuous_torusMap h.torusMap_add_one_left
    h.torusMap_add_one_right (Subtype.ext (h.coe_torusMap_zero.trans hb.symm)) 0 q
  rw [zpow_zero, one_mul] at h'
  exact h'

/-- The map of the image of a tube map onto its parallel, `ν (s, w) ↦ ν (s, 1)`, as a
continuous map into the complement of the core. -/
noncomputable def toParallel (h : IsTubeMap ν) :
    C(Set.range ν, ↥(Set.range fun s : ℝ => ν (s, 0))ᶜ) where
  toFun v := ⟨setDisc ν (v, 1), h.setDisc_notMem_core v one_ne_zero⟩
  continuous_toFun := Continuous.subtype_mk (h.continuous_setDisc.comp (by fun_prop)) _

end IsTubeMap

/-- **Loops can be pushed off the core of a solid torus.**  Let `ν` be a tube map in a space
`M`, with closed core and path-connected complement of the core.  Then the inclusion of the
complement of the core induces a surjection of fundamental groups at the point `ν (0, 1)`. -/
theorem map_subtypeVal_surjective_of_tube_apply_zero_one {ν : ℝ × ℂ → M} (h : IsTubeMap ν)
    (hcl : IsClosed (Set.range fun s : ℝ => ν (s, 0)))
    (hpc : IsPathConnected (Set.range fun s : ℝ => ν (s, 0))ᶜ) :
    Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Set.range fun s : ℝ => ν (s, 0))ᶜ, M))
      ⟨ν (0, 1), h.apply_mem_compl_core 0 one_ne_zero⟩) := by
  have hbU : ν (0, 1) ∈ (Set.range fun s : ℝ => ν (s, 0))ᶜ :=
    h.apply_mem_compl_core 0 one_ne_zero
  have hbV : ν (0, 1) ∈ Set.range ν := mem_range_self _
  have key := FundamentalGroup.eq_top_of_isOpen_union hcl.isOpen_compl
    h.isOpenMap.isOpen_range (IsTubeMap.compl_core_union_range ν) hpc
    (isPathConnected_range h.continuous) h.isPathConnected_compl_core_inter_range
    (w := ν (0, 1)) ⟨hbU, hbV⟩
    (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Set.range fun s : ℝ => ν (s, 0))ᶜ, M))
      ⟨ν (0, 1), hbU⟩).range ?_ ?_
  · intro g
    have hg : g ∈ (⊤ : Subgroup (FundamentalGroup M (ν (0, 1)))) := Subgroup.mem_top g
    rw [← key] at hg
    exact hg
  · -- loops inside the complement of the core
    intro c hc
    exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c.subtypeMk hc)), rfl⟩
  · -- loops inside the solid torus are pushed radially onto the boundary torus
    intro c hc
    let cV : Path (⟨ν (0, 1), hbV⟩ : Set.range ν) ⟨ν (0, 1), hbV⟩ := c.subtypeMk hc
    have hb0 : (⟨ν (0, 1), hbV⟩ : Set.range ν) = IsTubeMap.rangeMap ν (0, 1) := rfl
    let G : C(I × I, M) :=
      ⟨fun x => IsTubeMap.setDisc ν (cV x.1,
        (1 - ((x.2 : ℝ) : ℂ)) * IsTubeMap.discCoord ν (cV x.1) + ((x.2 : ℝ) : ℂ)),
        h.continuous_setDisc.comp ((cV.continuous.comp continuous_fst).prodMk
          ((continuous_const.sub (Complex.continuous_ofReal.comp
            (continuous_subtype_val.comp continuous_snd))).mul
              (h.continuous_discCoord.comp (cV.continuous.comp continuous_fst))
            |>.add (Complex.continuous_ofReal.comp
              (continuous_subtype_val.comp continuous_snd))))⟩
    have hc1 : ∀ t, IsTubeMap.setDisc ν (cV t, 1) ∈ (Set.range fun s : ℝ => ν (s, 0))ᶜ :=
      fun t => h.setDisc_notMem_core _ one_ne_zero
    let c' : Path (ν (0, 1)) (ν (0, 1)) :=
      { toFun := fun t => IsTubeMap.setDisc ν (cV t, 1)
        continuous_toFun := h.continuous_setDisc.comp (cV.continuous.prodMk continuous_const)
        source' := by rw [cV.source, hb0, h.setDisc_rangeMap]
        target' := by rw [cV.target, hb0, h.setDisc_rangeMap] }
    have hcc' : c.Homotopic c' := by
      refine Path.Homotopic.of_square_const G (fun t => ?_) (fun t => ?_) (fun r => ?_)
        (fun r => ?_)
      · show IsTubeMap.setDisc ν (cV t, (1 - (((0 : I) : ℝ) : ℂ)) *
          IsTubeMap.discCoord ν (cV t) + (((0 : I) : ℝ) : ℂ)) = c t
        rw [Icc.coe_zero, Complex.ofReal_zero, sub_zero, one_mul, add_zero,
          h.setDisc_discCoord]
        rfl
      · show IsTubeMap.setDisc ν (cV t, (1 - (((1 : I) : ℝ) : ℂ)) *
          IsTubeMap.discCoord ν (cV t) + (((1 : I) : ℝ) : ℂ)) = IsTubeMap.setDisc ν (cV t, 1)
        rw [Icc.coe_one, Complex.ofReal_one, sub_self, zero_mul, zero_add]
      · show IsTubeMap.setDisc ν (cV 0, (1 - ((r : ℝ) : ℂ)) * IsTubeMap.discCoord ν (cV 0) +
          ((r : ℝ) : ℂ)) = _
        rw [cV.source, hb0, h.discCoord_rangeMap, h.setDisc_rangeMap]
        congr 2
        ring
      · show IsTubeMap.setDisc ν (cV 1, (1 - ((r : ℝ) : ℂ)) * IsTubeMap.discCoord ν (cV 1) +
          ((r : ℝ) : ℂ)) = _
        rw [cV.target, hb0, h.discCoord_rangeMap, h.setDisc_rangeMap]
        congr 2
        ring
    have e : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c') :=
      congrArg FundamentalGroup.fromPath (Quotient.sound hcc')
    rw [e]
    exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c'.subtypeMk hc1)), rfl⟩

/-- **Loops can be pushed off the core of a solid torus**, at every base point.  Let
`ν : ℝ × ℂ → M` be a continuous open map that has period `2π` in the first variable and is
otherwise injective, with closed core `s ↦ ν (s, 0)` and path-connected complement of the core.
Then the inclusion of the complement of the core induces a surjection of fundamental groups at
every base point. -/
theorem map_subtypeVal_surjective_of_tube {ν : ℝ × ℂ → M} (hν : Continuous ν)
    (hνo : IsOpenMap ν) (hper : ∀ s w, ν (s + 2 * Real.pi, w) = ν (s, w))
    (hinj : ∀ s s' w w', ν (s, w) = ν (s', w') → w = w' ∧ ∃ k : ℤ, s - s' = k * (2 * Real.pi))
    (hcl : IsClosed (Set.range fun s : ℝ => ν (s, 0)))
    (hpc : IsPathConnected (Set.range fun s : ℝ => ν (s, 0))ᶜ)
    (b : ↥(Set.range fun s : ℝ => ν (s, 0))ᶜ) :
    Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Set.range fun s : ℝ => ν (s, 0))ᶜ, M)) b) := by
  have h : IsTubeMap ν := ⟨hν, hνo, hper, hinj⟩
  have : PathConnectedSpace ↥(Set.range fun s : ℝ => ν (s, 0))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 hpc
  let b₀ : ↥(Set.range fun s : ℝ => ν (s, 0))ᶜ :=
    ⟨ν (0, 1), h.apply_mem_compl_core 0 one_ne_zero⟩
  let f : C(↥(Set.range fun s : ℝ => ν (s, 0))ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let η : Path b₀ b := PathConnectedSpace.somePath _ _
  intro g
  obtain ⟨c₀, hc₀⟩ := map_subtypeVal_surjective_of_tube_apply_zero_one h hcl hpc
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath (η.map f.continuous)).symm g)
  refine ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath η c₀, ?_⟩
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hc₀, MulEquiv.apply_symm_apply]

/-- **Filling a solid torus kills exactly the meridian.**  Let `ν : ℝ × ℂ → M` be a continuous
open map that has period `2π` in the first variable and is otherwise injective, with closed core
`s ↦ ν (s, 0)` and path-connected complement of the core, and let `μ` be a meridian, a loop of
the complement of the core with `μ s = ν (0, e^{2πis})`.  Every homomorphism from the
fundamental group of the complement of the core to a group that is trivial on `μ` extends to a
homomorphism from the fundamental group of `M`. -/
theorem exists_monoidHom_comp_map_eq_of_tube {ν : ℝ × ℂ → M} (hν : Continuous ν)
    (hνo : IsOpenMap ν) (hper : ∀ s w, ν (s + 2 * Real.pi, w) = ν (s, w))
    (hinj : ∀ s s' w w', ν (s, w) = ν (s', w') → w = w' ∧ ∃ k : ℤ, s - s' = k * (2 * Real.pi))
    (hcl : IsClosed (Set.range fun s : ℝ => ν (s, 0)))
    (hpc : IsPathConnected (Set.range fun s : ℝ => ν (s, 0))ᶜ)
    {b : ↥(Set.range fun s : ℝ => ν (s, 0))ᶜ} (μ : Path b b)
    (hμ : ∀ s : I, (μ s : M) = ν (0, Complex.exp (2 * Real.pi * s * Complex.I)))
    {G : Type*} [Group G] (φ : FundamentalGroup ↥(Set.range fun s : ℝ => ν (s, 0))ᶜ b →* G)
    (hφ : φ (fromPath (Path.Homotopic.Quotient.mk μ)) = 1) :
    ∃ ψ : FundamentalGroup M (b : M) →* G,
      ψ.comp (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Set.range fun s : ℝ => ν (s, 0))ᶜ, M)) b) =
        φ := by
  have h : IsTubeMap ν := ⟨hν, hνo, hper, hinj⟩
  have hb : (b : M) = ν (0, 1) := IsTubeMap.coe_base_of_meridian μ hμ
  have hbV : (b : M) ∈ Set.range ν := ⟨(0, 1), hb.symm⟩
  have hbr : (⟨(b : M), hbV⟩ : Set.range ν) = IsTubeMap.rangeMap ν (0, 1) := Subtype.ext hb
  have hρb : h.toParallel ⟨(b : M), hbV⟩ = b := by
    apply Subtype.ext
    show IsTubeMap.setDisc ν (⟨(b : M), hbV⟩, 1) = b
    rw [hbr, h.setDisc_rangeMap, hb]
  have hVpc : IsPathConnected (Set.range ν) := isPathConnected_range h.continuous
  have hfg : ∀ c : FundamentalGroup ↥((Set.range fun s : ℝ => ν (s, 0))ᶜ ∩ Set.range ν)
      ⟨(b : M), b.2, hbV⟩,
      φ (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) _ c) =
        (φ.comp (mapOfEq h.toParallel hρb))
          (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) _ c) := by
    intro c
    obtain ⟨q, rfl⟩ : ∃ q, fromPath q = c := ⟨toPath c, rfl⟩
    induction q using Quotient.inductionOn with
    | _ γ =>
    let γU : Path b b := γ.map (continuous_inclusion inter_subset_left)
    let γV : Path (⟨(b : M), hbV⟩ : Set.range ν) ⟨(b : M), hbV⟩ :=
      γ.map (continuous_inclusion inter_subset_right)
    -- a continuous logarithm of the disc coordinate along the loop
    have hγ0 : γV 0 = IsTubeMap.rangeMap ν (0, 1) := γV.source.trans hbr
    have hγ1 : γV 1 = IsTubeMap.rangeMap ν (0, 1) := γV.target.trans hbr
    have hω : Continuous fun s : I => IsTubeMap.discCoord ν (γV s) :=
      h.continuous_discCoord.comp γV.continuous
    have hω0 : ∀ s : I, IsTubeMap.discCoord ν (γV s) ≠ 0 := fun s =>
      h.discCoord_ne_zero _ (γ s).2.1
    have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    obtain ⟨z, hz, hzω⟩ := CircleLog.exists_continuous_log _ hω hω0
    have hz0 : Complex.exp (z 0) = 1 := by rw [hzω, hγ0, h.discCoord_rangeMap]
    have hz1 : Complex.exp (z 1) = 1 := by rw [hzω, hγ1, h.discCoord_rangeMap]
    obtain ⟨m, hm⟩ : ∃ m : ℤ, z 1 - z 0 = m * (2 * Real.pi * Complex.I) := by
      have h' : Complex.exp (z 1 - z 0) = 1 := by rw [Complex.exp_sub, hz0, hz1, div_one]
      exact Complex.exp_eq_one_iff.1 h'
    -- the square that pushes the loop radially onto the boundary torus
    let G' : C(I × I, ↥(Set.range fun s : ℝ => ν (s, 0))ᶜ) :=
      ⟨fun x => ⟨IsTubeMap.setDisc ν (γV x.1,
          Complex.exp ((1 - ((x.2 : ℝ) : ℂ)) * (z x.1 - z 0))),
        h.setDisc_notMem_core _ (Complex.exp_ne_zero _)⟩,
        Continuous.subtype_mk (h.continuous_setDisc.comp
          ((γV.continuous.comp continuous_fst).prodMk (by fun_prop))) _⟩
    let pt : Path b b := (γV.map h.toParallel.continuous).cast hρb.symm hρb.symm
    have hbot : ∀ s, γU s = G' (s, 0) := by
      intro s
      apply Subtype.ext
      show (γV s : M) = IsTubeMap.setDisc ν (γV s,
        Complex.exp ((1 - (((0 : I) : ℝ) : ℂ)) * (z s - z 0)))
      have h' : Complex.exp ((1 - (((0 : I) : ℝ) : ℂ)) * (z s - z 0)) =
          IsTubeMap.discCoord ν (γV s) := by
        rw [Icc.coe_zero, Complex.ofReal_zero, sub_zero, one_mul, Complex.exp_sub, hz0, div_one,
          hzω]
      rw [h', h.setDisc_discCoord]
    have ht : ∀ s, pt s = G' (s, 1) := by
      intro s
      apply Subtype.ext
      show IsTubeMap.setDisc ν (γV s, 1) =
        IsTubeMap.setDisc ν (γV s, Complex.exp ((1 - (((1 : I) : ℝ) : ℂ)) * (z s - z 0)))
      rw [Icc.coe_one, Complex.ofReal_one, sub_self, zero_mul, Complex.exp_zero]
    have hl : ∀ r, Path.refl b r = G' (0, r) := by
      intro r
      apply Subtype.ext
      show (b : M) = IsTubeMap.setDisc ν (γV 0,
        Complex.exp ((1 - ((r : ℝ) : ℂ)) * (z 0 - z 0)))
      rw [sub_self, mul_zero, Complex.exp_zero, hγ0, h.setDisc_rangeMap, hb]
    have hr : ∀ r, h.meridianLoop hb (-m) r = G' (1, r) := by
      intro r
      apply Subtype.ext
      show (h.meridianLoop hb (-m) r : M) =
        IsTubeMap.setDisc ν (γV 1, Complex.exp ((1 - ((r : ℝ) : ℂ)) * (z 1 - z 0)))
      rw [h.meridianLoop_apply, hγ1, h.setDisc_rangeMap, hm]
      have h2 : (1 - ((r : ℝ) : ℂ)) * (m * (2 * Real.pi * Complex.I)) =
          2 * Real.pi * (((r : ℝ) * ((-m : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I +
            m * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hsq := Path.Homotopic.trans_of_square G' γU (h.meridianLoop hb (-m)) (Path.refl b) pt
      hbot hr hl ht
    have e1 : fromPath (Path.Homotopic.Quotient.mk (γU.trans (h.meridianLoop hb (-m)))) =
        fromPath (Path.Homotopic.Quotient.mk ((Path.refl b).trans pt)) :=
      congrArg fromPath (Quotient.sound hsq)
    have e2 : fromPath (Path.Homotopic.Quotient.mk (γU.trans (h.meridianLoop hb (-m)))) =
        fromPath (Path.Homotopic.Quotient.mk (h.meridianLoop hb (-m))) *
          fromPath (Path.Homotopic.Quotient.mk γU) := rfl
    have e3 : fromPath (Path.Homotopic.Quotient.mk ((Path.refl b).trans pt)) =
        fromPath (Path.Homotopic.Quotient.mk pt) *
          fromPath (Path.Homotopic.Quotient.mk (Path.refl b)) := rfl
    have e4 : fromPath (Path.Homotopic.Quotient.mk (Path.refl b)) = 1 := rfl
    rw [e2, e3, e4, mul_one, h.fromPath_meridianLoop hb μ hμ (-m)] at e1
    have e5 := congrArg φ e1
    rw [map_mul, map_zpow, hφ, one_zpow, one_mul] at e5
    show φ (fromPath (Path.Homotopic.Quotient.mk γU)) =
      (φ.comp (mapOfEq h.toParallel hρb)) (fromPath (Path.Homotopic.Quotient.mk γV))
    rw [MonoidHom.comp_apply, mapOfEq_apply]
    exact e5
  obtain ⟨ψ, ⟨h1, -⟩, -⟩ := existsUnique_monoidHom_of_isOpen_union hcl.isOpen_compl
    h.isOpenMap.isOpen_range (IsTubeMap.compl_core_union_range ν) hpc hVpc
    h.isPathConnected_compl_core_inter_range b.2 hbV φ
    (φ.comp (mapOfEq h.toParallel hρb)) hfg
  exact ⟨ψ, h1⟩

end FundamentalGroup
