/-
The complements of the saddles along the two bands have cyclic groups.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.FurtherProofs.HaydenSundberg.BandRelations
import Canon.Lemmas.FurtherProofs.HaydenSundberg.LinePotentials
import Canon.Lemmas.FurtherProofs.HaydenSundberg.RegionValues
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.StepPotentials
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TracePotentials

/-!
# The saddles along the two bands

Off the saddle along a band the vertical lines have values, which are those of the regions of the
diagram before the band move and of the diagram after it.  Next to a crossing nothing moves, so the
values are constant along the faces of both diagrams.  Hence they lie in one coset of a cyclic
subgroup, and the complement of the saddle has a cyclic group.

## Main results

* `FurtherProofs.HaydenSundberg.hasCyclicPotentials_of_isSaddleStep`.
-/

open Set Filter Topology ComplexCurve Diagram VanKampen Knot Knot.HaydenSundberg Function

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The point of the plane with a given complex coordinate. -/
def placeOf (z : ℂ) : E2 := !₂[z.re, z.im]

theorem continuous_placeOf : Continuous placeOf := by
  unfold placeOf
  fun_prop

theorem planeToComplex_placeOf (z : ℂ) : planeToComplex (placeOf z) = z :=
  Complex.ext (planeToComplex_re _) (planeToComplex_im _)

theorem placeOf_planeToComplex (x : E2) : placeOf (planeToComplex x) = x :=
  planeToComplex_injective (planeToComplex_placeOf _)

/-- Places in the complex plane, heights and times as points of space and time. -/
def ofPlaces : ℂ × ℝ × ℝ ≃ₜ E3 × ℝ where
  toFun q := (!₂[q.1.re, q.1.im, q.2.1], q.2.2)
  invFun p := (planeToComplex (vertProj p.1), p.1 2, p.2)
  left_inv q := Prod.ext (planeToComplex_placeOf q.1) rfl
  right_inv p := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i
    exacts [planeToComplex_re _, planeToComplex_im _, rfl]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have h : Continuous vertProj := by
      unfold vertProj
      fun_prop
    fun_prop

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : Knot.LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- The heights of a cobordism are bounded. -/
theorem exists_forall_height (E : Knot.LinkCobordism F.link G.link) :
    ∃ C : ℝ, ∀ q ∈ ofPlaces ⁻¹' E.carrier, |q.2.1| ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (E.isCompact'.image (f := fun p => p.1 2) (by fun_prop)).isBounded
  refine ⟨C, fun q hq => ?_⟩
  have key : ∀ x t, (x, t) ∈ E.carrier → |x 2| ≤ C := fun x t h => by
    rcases le_total t 0 with h0 | h0
    · exact hC _ ⟨(x, 0), ⟨(mem_carrier_iff_of_le_zero E le_rfl).2
        ((mem_carrier_iff_of_le_zero E h0).1 h), le_rfl, zero_le_one⟩, rfl⟩
    rcases le_total t 1 with h1 | h1
    · exact hC _ ⟨(x, t), ⟨h, h0, h1⟩, rfl⟩
    · exact hC _ ⟨(x, 1), ⟨(mem_carrier_iff_of_one_le E le_rfl).2
        ((mem_carrier_iff_of_one_le E h1).1 h), zero_le_one, le_rfl⟩, rfl⟩
  exact key _ _ hq

/-- The points of a link over a place are those of the drawing of its diagram. -/
theorem ofPlaces_mem_carrier_iff {A : X.1.toRaw.ComplexDrawing X.2.toRaw F.n}
    (hA : ∀ i t, A.curve i t = planeToComplex (F.diagram i t)) (z : ℂ) (h t : ℝ) :
    (ofPlaces (z, h, t)).1 ∈ F.link.carrier ↔ ∃ i s, A.curve i s = z ∧ F.link i s 2 = h := by
  have h1 : ∀ i s, F.link i s = (ofPlaces (z, h, t)).1 ↔
      A.curve i s = z ∧ F.link i s 2 = h := fun i s => by
    have h2 : F.link i s = (ofPlaces (z, h, t)).1 ↔ (F.link i s, t) = ofPlaces (z, h, t) :=
      ⟨fun h => Prod.ext h rfl, congrArg Prod.fst⟩
    rw [h2, ← ofPlaces.symm_apply_eq, hA, F.isProjectionOf.1]
    exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg (fun q => q.2.1) h⟩,
      fun h => Prod.ext h.1 (Prod.ext h.2 rfl)⟩
  simp only [Link.carrier, mem_iUnion, mem_range, h1]

/-- The two points of a link over a crossing have different heights. -/
theorem exists_heights_of_mem_crossings {x : E2} (hx : x ∈ F.diagram.crossings) :
    ∃ y ∈ F.link.carrier, ∃ y' ∈ F.link.carrier, vertProj y = x ∧ vertProj y' = x ∧ y 2 < y' 2 := by
  obtain ⟨i, j, s, t, rfl, h2, hne, ho, -⟩ := F.diagram.exists_over_of_mem_crossings hx
  refine ⟨F.link j t, mem_iUnion.2 ⟨j, t, rfl⟩, F.link i s, mem_iUnion.2 ⟨i, s, rfl⟩,
    by rw [← F.isProjectionOf.1, h2], (F.isProjectionOf.1 i s).symm,
    (F.isProjectionOf.2 i j s t h2.symm hne).1 ho⟩

/-- **Off the square of a saddle nothing moves**, and the square does not contain a crossing. -/
theorem exists_isClosed_of_isSaddleStep (hs : IsSaddleStep F G E s) :
    ∃ R : Set E2, IsClosed R ∧ (∀ x ∈ F.diagram.crossings, x ∉ R) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, vertProj x ∉ R → ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier) := by
  obtain ⟨e, h, τ, γ, -, -, hout, hin, -⟩ := hs
  have h0 := left_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)
  refine ⟨e '' unitSquare, ?_, fun x hx hxR => ?_, fun t ht x hx => hout t ht x hx⟩
  · rw [← e.preimage_symm]
    have hc : Continuous e.symm := AffineMap.continuous_of_finiteDimensional e.symm.toAffineMap
    have h1 : IsClosed unitSquare := by
      unfold unitSquare
      exact (isClosed_le (f := fun z : E2 => |z 0|) (by fun_prop) continuous_const).inter
        (isClosed_le (f := fun z : E2 => |z 1|) (by fun_prop) continuous_const)
    exact h1.preimage hc
  · obtain ⟨y, hy, y', hy', h1, h2, hlt⟩ := exists_heights_of_mem_crossings hx
    have key : ∀ z ∈ F.link.carrier, vertProj z = x → z 2 = h := fun z hz hzx =>
      ((hin 0 h0 z (by rw [vertCylinder, mem_preimage, hzx]; exact hxR)).1
        ((mem_carrier_iff_of_le_zero E le_rfl).2 hz)).1
    rw [key y hy h1, key y' hy' h2] at hlt
    exact hlt.false

section Sectors

variable {A : X.1.toRaw.ComplexDrawing X.2.toRaw F.n} {B : Y.1.toRaw.ComplexDrawing Y.2.toRaw G.n}

/-- The direction of a dart in the drawing of a frame. -/
theorem dir_eq_planeToComplex (hA : ∀ i t, A.velocity i t = planeToComplex (deriv (F.diagram i) t))
    (hc : A.comp = F.comp) (hp : A.par = F.par) (d : X.1.Dart) :
    A.dir d = planeToComplex (F.dartDir d) := by
  show (X.2.toRaw.sgn d : ℂ) * A.velocity (A.comp d) (A.par d) = _
  rw [hc, hp, hA]
  unfold RawPD.Orientation.sgn Frame.dartDir
  show ((if X.2.out d = true then (1 : ℝ) else -1 : ℝ) : ℂ) * _ = _
  split_ifs <;> simp

variable {H : Type} [Group H] {Φ : ∀ a b : ℂ × ℝ × ℝ, Path a b → H} {φ ψ : ℂ × ℝ × ℝ → H}

/-- **The sectors at a crossing keep their values** while a saddle happens elsewhere. -/
theorem HasSectorValue.eq_of_isSaddleStep (hs : IsSaddleStep F G E s)
    (hA : ∀ i t, A.curve i t = planeToComplex (F.diagram i t))
    (hAv : ∀ i t, A.velocity i t = planeToComplex (deriv (F.diagram i) t))
    (hAc : A.comp = F.comp) (hAp : A.par = F.par)
    (hB : ∀ i t, B.curve i t = planeToComplex (G.diagram i t))
    (hBv : ∀ i t, B.velocity i t = planeToComplex (deriv (G.diagram i) t))
    (hBc : B.comp = G.comp) (hBp : B.par = G.par)
    (hφ : IsPotentialMod Φ ⊥ (freeAbove (ofPlaces ⁻¹' E.carrier)) φ)
    (hψ : IsPotentialMod Φ ⊥ (freeBelow (ofPlaces ⁻¹' E.carrier)) ψ)
    {d : X.1.Dart} {d' : Y.1.Dart} (hd : s.dart d d') (hr : s.dart (X.1.rot d) (Y.1.rot d'))
    {v v' : H} (hv : HasSectorValue A (ofPlaces ⁻¹' E.carrier) φ ψ 0 d v)
    (hv' : HasSectorValue B (ofPlaces ⁻¹' E.carrier) φ ψ 1 d' v') : v = v' := by
  obtain ⟨R, hR, hcr, hstat⟩ := exists_isClosed_of_isSaddleStep hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hT, -⟩ := hs
  have hpoint : B.point d' = A.point d := by
    show B.curve (B.comp d') (B.par d') = A.curve (A.comp d) (A.par d)
    rw [hB, hA, hBc, hBp, hAc, hAp]
    exact congrArg planeToComplex ((hT d d').1 hd).1.symm
  have hdir : ∀ {e e'}, s.dart e e' → ∃ r : ℝ, 0 < r ∧ B.dir e' = r * A.dir e := fun {e e'} h => by
    have hne : F.dartDir e ≠ 0 := fun h0 => A.dir_ne_zero e (by
      rw [dir_eq_planeToComplex hAv hAc hAp, h0, map_zero])
    have hne' : G.dartDir e' ≠ 0 := fun h0 => B.dir_ne_zero e' (by
      rw [dir_eq_planeToComplex hBv hBc hBp, h0, map_zero])
    obtain ⟨r, hr, h1⟩ := ((hT e e').1 h).2.exists_pos_left hne hne'
    refine ⟨r, hr, ?_⟩
    rw [dir_eq_planeToComplex hAv hAc hAp, dir_eq_planeToComplex hBv hBc hBp, ← h1, map_smul,
      Complex.real_smul]
  obtain ⟨r, hr0, h1⟩ := hdir hd
  obtain ⟨r', hr0', h1'⟩ := hdir hr
  -- near the crossing nothing moves
  have hnear : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      placeOf (A.point d + ε * (r * A.dir d + r' * A.dir (X.1.toRaw.rot d))) ∉ R := by
    refine nhdsWithin_le_nhds (ContinuousAt.preimage_mem_nhds (t := Rᶜ) ?_ ?_)
    · exact (continuous_placeOf.comp (by fun_prop)).continuousAt
    · refine hR.isOpen_compl.mem_nhds ?_
      rw [Complex.ofReal_zero, zero_mul, add_zero]
      show placeOf (A.curve (A.comp d) (A.par d)) ∉ R
      rw [hA, placeOf_planeToComplex, hAc, hAp]
      exact hcr _ (F.isMarking.toRaw.mem_crossings d)
  obtain ⟨ε, ⟨hf, hl⟩, ⟨-, hl'⟩, hε⟩ :=
    ((hv r r' hr0 hr0').and ((hv' 1 1 one_pos one_pos).and hnear)).exists
  set z := A.point d + ε * (r * A.dir d + r' * A.dir (X.1.toRaw.rot d))
  have e1 : B.point d' + ε * ((1 : ℝ) * B.dir d' + (1 : ℝ) * B.dir (Y.1.toRaw.rot d')) = z := by
    rw [hpoint, Complex.ofReal_one, one_mul, one_mul]
    exact congrArg₂ (fun a b => A.point d + ε * (a + b)) h1 h1'
  rw [e1] at hl'
  rw [← hl, ← hl']
  refine lineValue_eq_of_joinedIn hφ hψ (JoinedIn.ofLine (f := fun u => (z, u)) (by fun_prop) rfl
    rfl ?_)
  rintro _ ⟨u, hu, rfl⟩ k hk
  exact hf k ((mem_carrier_iff_of_le_zero E le_rfl).2 ((hstat u hu (ofPlaces (z, k, u)).1 hε).1 hk))

end Sectors

/-- Off a crossing a link has one point at most over a place. -/
theorem mem_freeAbove_union_freeBelow {t : ℝ}
    (ht : ∀ x, (x, t) ∈ E.carrier ↔ x ∈ F.link.carrier) {z : ℂ} {k : ℝ}
    (hz : z ∉ planeToComplex '' F.diagram.crossings) (hk : (z, k, t) ∉ ofPlaces ⁻¹' E.carrier) :
    (z, k, t) ∈ freeAbove (ofPlaces ⁻¹' E.carrier) ∪ freeBelow (ofPlaces ⁻¹' E.carrier) := by
  by_contra hcon
  simp only [mem_union, freeAbove, freeBelow, mem_ofPred_eq, not_or, not_forall, not_not] at hcon
  obtain ⟨⟨h₁, hkh, hm₁⟩, h₂, hhk, hm₂⟩ := hcon
  have key : ∀ {h}, (z, h, t) ∈ ofPlaces ⁻¹' E.carrier →
      ∃ i s, F.link i s = (ofPlaces (z, h, t)).1 := fun hm => by
    obtain ⟨i, s, h1⟩ := mem_iUnion.1 ((ht _).1 hm)
    exact ⟨i, s, h1⟩
  obtain ⟨i, s, h1⟩ := key hm₁
  obtain ⟨j, s', h2⟩ := key hm₂
  have e1 : F.diagram i s = placeOf z := by
    rw [F.isProjectionOf.1, h1]
    rfl
  have e2 : F.diagram j s' = placeOf z := by
    rw [F.isProjectionOf.1, h2]
    rfl
  refine hz ⟨placeOf z, e1 ▸ F.diagram.mem_crossings (e1.trans e2.symm) fun hs => hk ?_,
    planeToComplex_placeOf z⟩
  have h3 : F.link i s = F.link j s' := by
    obtain ⟨rfl, m, hm⟩ := hs
    rw [← sub_add_cancel s s', hm, add_comm]
    exact (F.link.periodic i).int_mul m s'
  have h4 : h₁ = h₂ := congrArg (fun x : E3 => x 2) (h1.symm.trans (h3.trans h2))
  rwa [le_antisymm hkh (h4 ▸ hhk)]

/-- **The saddles along the bands have cyclic groups.** -/
theorem hasCyclicPotentials_of_isSaddleStep {i : Fin 2} {F : Frame knotCode}
    {G : Frame (bandCode i)} {E : Knot.LinkCobordism F.link G.link}
    (hs : IsSaddleStep F G E (bandStep i)) : HasCyclicPotentials E := by
  intro H _ Φ hΦ
  obtain ⟨A, hA, hAv, hAc, hAp⟩ := F.isMarking.toRaw.exists_complexDrawing
  obtain ⟨B, hB, hBv, hBc, hBp⟩ := G.isMarking.toRaw.exists_complexDrawing
  obtain ⟨C, hC⟩ := exists_forall_height E
  have hm : ∀ p ∈ ofPlaces ⁻¹' E.carrier, -C - 1 < p.2.1 := fun p hp => by
    linarith [(abs_le.1 (hC p hp)).1]
  have hM : ∀ p ∈ ofPlaces ⁻¹' E.carrier, p.2.1 < C + 1 := fun p hp => by
    linarith [(abs_le.1 (hC p hp)).2]
  have hΨ := hΦ.comap ofPlaces.continuous
  rw [preimage_compl] at hΨ
  obtain ⟨φ, hφ⟩ := exists_isPotentialMod_freeAbove hΨ hM
  obtain ⟨ψ, hψ⟩ := exists_isPotentialMod_freeBelow hΨ hm
  have : Nonempty knotCode.1.toRaw.Crossing := ⟨(0 : Fin 17)⟩
  have : Nonempty (bandCode i).1.toRaw.Crossing := ⟨(0 : Fin 17)⟩
  obtain ⟨g, hgF, hgs, hgall, hgc⟩ := exists_regionValue hAc hAp isPieceMap_knotPD rfl
    (fun z h => (mem_carrier_iff_of_le_zero E le_rfl).trans (ofPlaces_mem_carrier_iff hA z h 0))
    hΨ hφ hψ
  obtain ⟨g', hgG, hgs', -, -⟩ := exists_regionValue hBc hBp (isPieceMap_bandPD i) rfl
    (fun z h => (mem_carrier_iff_of_one_le E le_rfl).trans (ofPlaces_mem_carrier_iff hB z h 1))
    hΨ hφ hψ
  -- the values of the regions before and after the saddle are the same
  have heq : ∀ d : Fin 17 × ZMod 4, g (d.1, d.2 + 1) = g' (d.1, d.2 + 1) := fun d =>
    HasSectorValue.eq_of_isSaddleStep hs hA hAv hAc hAp hB hBv hBc hBp hφ hψ (d := d) (d' := d)
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (hgs d) (hgs' d)
  have heq' : ∀ d : Fin 17 × ZMod 4, g d = g' d := fun ⟨c, j⟩ => by
    have h1 := heq (c, j - 1)
    rwa [sub_add_cancel] at h1
  obtain ⟨b, m, hbm⟩ := exists_forall_mem_zpowers_of_faces i (g := g) hgF
    (fun x => by
      rw [heq', heq']
      exact hgG x) fun c => hgc c rfl
  obtain ⟨ε, hε, hbot⟩ := E.bottom'
  have hN : ∀ q ∈ freeLines (ofPlaces ⁻¹' E.carrier), q.2 < ε →
      lineValue φ ψ q * (g b)⁻¹ ∈ Subgroup.zpowers m := fun ⟨z, t⟩ hq hqε => by
    have hj : JoinedIn (freeLines (ofPlaces ⁻¹' E.carrier)) (z, t) (z, 0) := by
      refine JoinedIn.ofLine (f := fun u => (z, (1 - u) * t)) (by fun_prop) (by simp) (by simp) ?_
      rintro _ ⟨u, hu, rfl⟩ k hk
      refine hq k (((hbot t hqε).1 _).2 (((hbot _ ?_).1 _).1 hk))
      change t < ε at hqε
      rcases le_total t 0 with h | h <;> nlinarith [hu.1, hu.2]
    rw [lineValue_eq_of_joinedIn hφ hψ hj]
    obtain ⟨d, hd⟩ := hgall z hj.target_mem
    rw [hd]
    exact hbm d
  obtain ⟨χ, hχ⟩ := exists_isPotentialMod_of_lineValue hΨ
    ((isClosed_carrier E).preimage ofPlaces.continuous) hm hM hφ hψ hN
    (F.diagram.finite_crossings.image planeToComplex) fun p hp hpε hpX =>
      mem_freeAbove_union_freeBelow (hbot _ hpε).1 hpX hp
  obtain ⟨κ, hκ, -⟩ := extendsUp_of_isSaddleStep hs hΦ (φ := fun p => χ (ofPlaces.symm p))
    (.of_homeomorph ofPlaces (hχ.mono fun p hp => ⟨hp.1, hp.2.out.trans_lt hε⟩))
  exact ⟨m, κ, hκ.mono fun p hp => ⟨hp, trivial⟩⟩

end FurtherProofs.HaydenSundberg

end
