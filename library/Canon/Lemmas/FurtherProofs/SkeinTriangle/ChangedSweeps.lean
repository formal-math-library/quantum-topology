/-
Sweeps which are isomorphisms are carried to other bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ExistsReplicas
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.FaceFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.InvertibleSweeps
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.LiesIn
import Canon.Lemmas.FurtherProofs.SkeinTriangle.IsoSweeps

/-!
# Sweeps in a bundle which is changed on a compact set

A bundle is changed on a compact set, so that a wall without critical connections appears there.  If
the sweeps between walls of the new bundle are invertible and the differentials of the slices at the
ends are zero, then the sweeps between the same walls of the given bundle are isomorphisms.

## Main result

* `FurtherProofs.SkeinTriangle.exists_isIsoSweep_of_hasUnitSweeps`
-/

open scoped Quaternion
open Set Manifold
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.SkeinTriangle

open Orbifold Bordism SingularCube

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {F₁ : QuaternionBundle T₁} {r : ℝ} {N H : FloerSlice}
  {K₁ K₁' : Wall F₁ N.datum r} {O A : Set M}

open FloerSlice Matrix in
/-- If the differential is zero, then invertible matrices are isomorphisms of the homology. -/
private theorem isHomologyIso_of_isUnit (hN : N.differential = 0)
    {A : Matrix N.Generator N.Generator ℤ} (hA : IsUnit A) :
    IsHomologyIso N.boundary N.boundary (ofMatrix A) := by
  have h0 (a : N.Chain) : N.boundary a = 0 := DFunLike.coe_injective <| by
    rw [boundary, coe_ofMatrix, hN, vecMul_zero]
    rfl
  obtain ⟨⟨A, B, hAB, hBA⟩, rfl⟩ := hA
  have h1 {A B : Matrix N.Generator N.Generator ℤ} (h : A * B = 1) (a : N.Chain) :
      ofMatrix B (ofMatrix A a) = a := DFunLike.coe_injective <| by
    rw [coe_ofMatrix, coe_ofMatrix, vecMul_vecMul, h, vecMul_one]
  refine ⟨fun a b _ hb => ⟨0, (map_zero _).trans ((map_zero (ofMatrix B)).symm.trans
    ((congrArg (ofMatrix B) ((h0 b).symm.trans hb)).trans (h1 hAB a)))⟩,
      fun b _ => ⟨ofMatrix B b, 0, h0 _, ?_⟩⟩
  rw [map_zero, add_zero]
  exact h1 hBA b

/-- **The same wall of the other bundle** `F₁`, inside of the part between two slices. -/
private theorem exists_inner {hO : IsOpen O} (X : Passage K₁ K₁') (hr : 0 < r)
    (hFO : F.toMetricBundle.IsIdentification F₁.toMetricBundle (.ofSet O hO)) (hAO : A ⊆ O)
    (hK : ∀ x ∈ A, x ∉ K₁.core ∧ r + 4 ≤ K₁.place x)
    (hK' : ∀ x ∈ A, x ∉ K₁'.core ∧ K₁'.place x ≤ -(r + 4)) {J : Wall F H.datum r}
    (hJ : J.LiesIn A) : ∃ (J₁ : Wall F₁ H.datum r) (I₁ : WallPart (fun _ : Unit => J₁) fun _ => 1),
      J₁.core = J.core ∧ (∀ x, J₁.metric.toFun x = J.metric.toFun x) ∧ J₁.LiesIn A ∧
        J.IsReplica J₁ (.refl M) Oᶜ ∧ Nonempty (X.toWallPart.Inner I₁) := by
  obtain ⟨J₁, h1, h2, -, h3, h4⟩ := J.exists_isReplica_refl hFO (hJ.core_subset.trans hAO)
  have h5 : J₁.LiesIn A := ⟨h1 ▸ hJ.core_subset, fun hx => hJ.mem (h2 ▸ hx)⟩
  have := H.connectedSpace
  have := N.connectedSpace
  have hv : ∀ k, J₁.AreApart (Sum.rec (fun _ => K₁) (fun _ => K₁') k :
      Wall F₁ (slice (fun _ : Unit => N) (fun _ : Unit => N) k) r) 1 (endSign Unit Unit k) :=
    Sum.rec (fun _ => h5.areApart (w' := K₁) (δ := -1) fun x hx => ⟨(hK x hx).1, by
      linarith [(hK x hx).2]⟩)
      fun _ => h5.areApart (w' := K₁') (δ := 1) fun x hx => ⟨(hK' x hx).1, by
        linarith [(hK' x hx).2]⟩
  have h0 (k) : Nonempty (slice (fun _ : Unit => N) (fun _ : Unit => N) k).Slice := by
    rcases k with k | k
    exacts [N.connectedSpace.toNonempty, N.connectedSpace.toNonempty]
  obtain ⟨I₁⟩ := X.toWallPart.nonempty_inside hr.le hv
  exact ⟨J₁, I₁, h1, h3, h5, h4, X.toWallPart.nonempty_inner I₁ hr hv⟩

/-- **Isomorphisms are carried from a bundle which is changed on a compact set.**  The bundle `F₁`
is `F` on the open set `O`, which contains the slices `K` and `K'` and the place `A` of the walls
between them.  If there are data inside of the wall `J'` of `F₁` to which all sweeps are invertible
that begin before `v`, then there are data inside of the wall `J'` of `F` to which all sweeps are
isomorphisms of the homology that begin in `A'`, which lies before `v`. -/
theorem exists_isIsoSweep_of_hasUnitSweeps (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    -- the two bundles
    (hT : T₁.IsPositive T (.refl M)) {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV : ∀ x p q, V x (p * q) = V x p * V x q)
    (hF : F.toMetricBundle.IsCovered F₁.toMetricBundle (.refl M) V) {hO : IsOpen O}
    (hOc : IsCompact Oᶜ) (hVO : ∀ x ∈ O, V x = .refl ℝ ℍ[ℝ])
    (hFO : F.toMetricBundle.IsIdentification F₁.toMetricBundle (.ofSet O hO))
    -- the slices
    (hN : N.differential = 0) {K K' : Wall F N.datum r} (hKK : K.IsReplica K₁ (.refl M) Oᶜ)
    (hKK' : K'.IsReplica K₁' (.refl M) Oᶜ) (X : Passage K₁ K₁') (hAO : A ⊆ O)
    (hK : ∀ x ∈ A, x ∉ K₁.core ∧ r + 4 ≤ K₁.place x)
    (hK' : ∀ x ∈ A, x ∉ K₁'.core ∧ K₁'.place x ≤ -(r + 4)) {L : SliceDatum (𝓡 3)}
    {v : Wall F₁ L r} {A' : Set M} (hv : ∀ x ∈ A', x ∉ v.core ∧ v.place x ≤ -(r + 4)) {Z : Slab r}
    (hr : 23 ≤ r) (hZ : 21 ≤ Z.lower) (hZ' : Z.upper + 21 ≤ 2 * r)
    -- the wall where the sweeps end
    {H' : FloerSlice} {J' : Wall F H'.datum r} (hJ' : J'.LiesIn A)
    {I' : WallPart (fun _ : Unit => J') fun _ => 1}
    (hI' : ∀ V' : Family I'.bundle Unit, I'.IsComplete V' 4 → V'.HasDimensionsAlong I'.ends ⊤ 1)
    (h : ∀ {J₁' : Wall F₁ H'.datum r}, J₁'.core = J'.core →
      (∀ x, J₁'.metric.toFun x = J'.metric.toFun x) →
      ∀ {I₁' : WallPart (fun _ : Unit => J₁') fun _ => 1} {O' : Passage.Outside J₁' K₁ K₁'}
        (n' : X.WallNeck I₁' O'),
        (∀ V' : Family I₁'.bundle Unit, I₁'.IsComplete V' 4 →
          V'.HasDimensionsAlong I₁'.ends ⊤ 1) →
          ∃ V', I₁'.IsComplete V' 4 ∧ Passage.HasUnitSweeps n' v Z 14 V') :
    ∃ V' : Family I'.bundle Unit, I'.IsComplete V' 4 ∧
      ∀ {H : FloerSlice} {J : Wall F H.datum r}, J.LiesIn (A ∩ A') →
        ∀ {I : WallPart (fun _ : Unit => J) fun _ => 1} {V : Family I.bundle Unit},
          I.IsComplete V 7 → V.HasDimensionsAlong I.ends ⊤ 1 → ∀ (p : Passage K K')
            (e : p.toWallPart.Inner I) (e' : p.toWallPart.Inner I'), IsIsoSweep e e' Z V V' 14 := by
  have hR := (QuaternionBundle.isEquivalence_of_isCovered hT hV hF hO hOc hVO hFO).isReplica
  have hr0 : 0 < r := by linarith
  -- the bundle is not changed inside of walls in `A`
  have hI {H : FloerSlice} {J : Wall F H.datum r} (hJ : J.LiesIn A)
      (I : WallPart (fun _ : Unit => J) fun _ => 1) (x) (hx : x ∈ Oᶜ) : x ∉ I.part := fun h => by
    have h1 := I.isPiece.mem_iff.1 h ()
    rw [one_mul] at h1
    exact hx (hAO (hJ.mem (by linarith)))
  obtain ⟨J₁', I₁', h1, h2, -, h3, ⟨e₁'⟩⟩ := exists_inner X hr0 hFO hAO hK hK' hJ'
  have h4 : I'.IsReplica I₁' (.refl M) Oᶜ := ⟨fun _ => h3, fun _ => trivial, fun _ => trivial⟩
  obtain ⟨j, -, h5, h6⟩ := h4.exists_symm hR hr0.le (hI hJ' I')
  obtain ⟨V₁', h7, h8⟩ := h h1 h2 e₁'.neck (h5.hasDimensionsAlong_of_forall h6 hM hM
    (fun _ => H'.isMorse) hr0.le (fun _ h => h.elim) (by norm_num) hI')
  obtain ⟨V', h9, h10⟩ := h4.exists_isCopy hR hM (fun _ => H'.isMorse) hr0.le (hI hJ' I')
    (by norm_num) h7
  refine ⟨V', h9, fun {H J} hJ {I V} hV hVd p e e' => ?_⟩
  have hJA := hJ.mono inter_subset_left
  obtain ⟨J₁, I₁, -, -, h11, h12, ⟨e₁⟩⟩ := exists_inner X hr0 hFO (inter_subset_left.trans hAO)
    (fun x hx => hK x hx.1) (fun x hx => hK' x hx.1) hJ
  have h13 : I.IsReplica I₁ (.refl M) Oᶜ := ⟨fun _ => h12, fun _ => trivial, fun _ => trivial⟩
  obtain ⟨V₁, h14, h15, h16⟩ := h13.exists_isCopy_symm hR hM (fun _ => H.isMorse) hr0.le (hI hJA I)
    (by norm_num) hV
  have h17 := isIsoSweep_of_isReplica (p := X) (a := e₁) (a' := e₁') (p₁ := p) (a₁ := e) (a₁' := e')
    (S := Z) (c := 7) (i := .refl M) hM hM
    ⟨Sum.rec (fun _ => hKK) fun _ => hKK', fun _ => trivial, fun _ => trivial⟩ hR h12 h3 (hI hJA I)
    (hI hJ' I') (by norm_num) (by linarith) (by linarith) (by linarith) h14
    (h7.mono (by norm_num)) hV (h9.mono (by norm_num)) h15 h10 fun {P} hP => ?_
  · norm_num at h17
    exact h17
  · norm_num at hP
    exact isHomologyIso_of_isUnit hN (h8 e₁.neck (h11.areApart fun x hx => ⟨(hv x hx.2).1, by
      linarith [(hv x hx.2).2]⟩) (h14.mono (by norm_num)) (h16 hVd) hP)

end FurtherProofs.SkeinTriangle
