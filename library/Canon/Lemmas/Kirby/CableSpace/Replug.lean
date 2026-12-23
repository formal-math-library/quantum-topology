/-
Tubes of parallel circles inside the solid tori of a tube.
-/
import Canon.Lemmas.Clasper.TubeShrink
import Canon.Lemmas.Kirby.CableSpace.Orientation
import Canon.Lemmas.Knot.TubeTopology

/-!
# Plug families

A plug family sends each of `m` planes into the plane over one of `n` components, disjointly and
preserving orientation.  It turns a tube of a link into a tube of parallel copies of its
components inside the solid tori, as a cable tube is.  Plug families compose, and a family of
real holes gives a link equivalent to the cable with as many copies.

## Main definitions

* `Knot.Tube.PlugFamily`, `Knot.Tube.PlugFamily.comp`: the families.
* `Knot.Tube.plugTube`: the tube of a family.

## Main results

* `Knot.Tube.PlugFamily.equivalent_cableLink`: real holes give the cable up to isotopy.
* `Knot.Tube.PlugFamily.preservesOrientation`: the tube preserves orientation.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Knot.Tube

/-- A map of the plane with positive derivative at zero and injective derivatives everywhere
preserves orientation over the line. -/
theorem preservesAt_plug {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hi : ∀ w, Function.Injective (fderiv ℝ f w)) {r : ℝ} (hr : 0 < r)
    (h0 : HasFDerivAt f (r • ContinuousLinearMap.id ℝ ℂ) 0) (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (fun p : ℝ × ℂ => (p.1, f p.2)) p := by
  have hd : ∀ x : ℝ × ℂ, HasFDerivAt (fun p : ℝ × ℂ => (p.1, f p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((fderiv ℝ f x.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) x := fun x =>
    hasFDerivAt_fst.prodMk
      (((hf.differentiable (by simp) x.2).hasFDerivAt).comp x hasFDerivAt_snd)
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, f p.2) :=
    contDiff_fst.prodMk (hf.comp contDiff_snd)
  refine Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
    (fun x _ => (hc.contMDiff.of_le (by simp)).contMDiffAt)
    (fun x _ => ?_) (mem_univ (0 : ℝ × ℂ)) ?_ (mem_univ p)
  · rw [mfderiv_eq_fderiv, (hd x).fderiv]
    have hinj : Function.Injective ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((fderiv ℝ f x.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) := fun a b hab =>
      Prod.ext (congrArg Prod.fst hab :) (hi x.2 (congrArg Prod.snd hab :))
    exact ⟨hinj, LinearMap.surjective_of_injective (f :=
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((fderiv ℝ f x.2).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ))).toLinearMap) hinj⟩
  · refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [(hd 0).fderiv, Prod.snd_zero, h0.fderiv]
    have hmap : (((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((r • ContinuousLinearMap.id ℝ ℂ).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ))) : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) =
        LinearMap.prodMap LinearMap.id (r • LinearMap.id) := by
      ext <;> simp
    change 0 < LinearMap.det (((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((r • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) :
        (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ)
    rw [hmap, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id,
      Complex.finrank_real_complex]
    positivity

/-- Disjoint orientation preserving planes over the components of a link with `n` components. -/
structure PlugFamily (n m : ℕ) where
  /-- The component over which a plane lies. -/
  idx : Fin m → Fin n
  /-- The plane in the plane over that component. -/
  plug : Fin m → ℂ → ℂ
  contDiff : ∀ k, ContDiff ℝ ∞ (plug k)
  injective_fderiv : ∀ k w, Function.Injective (fderiv ℝ (plug k) w)
  eq_and_eq : ∀ k l v w, idx k = idx l → plug k v = plug l w → k = l ∧ v = w
  preservesAt : ∀ k p,
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (fun p : ℝ × ℂ => (p.1, plug k p.2)) p

namespace PlugFamily

variable {n m p : ℕ}

/-- The family of the planes themselves. -/
protected def id (n : ℕ) : PlugFamily n n where
  idx k := k
  plug _ w := w
  contDiff _ := contDiff_id
  injective_fderiv _ w := by
    rw [show (fun w : ℂ => w) = id from rfl, fderiv_id]
    exact Function.injective_id
  eq_and_eq _ _ _ _ h h' := ⟨h, h'⟩
  preservesAt _ := Manifold.Orientation.preservesAt_id _

/-- Families compose. -/
def comp (P : PlugFamily n m) (Q : PlugFamily m p) : PlugFamily n p where
  idx l := P.idx (Q.idx l)
  plug l := P.plug (Q.idx l) ∘ Q.plug l
  contDiff l := (P.contDiff _).comp (Q.contDiff l)
  injective_fderiv l w := by
    rw [fderiv_comp w ((P.contDiff _).differentiable (by simp) _)
      ((Q.contDiff l).differentiable (by simp) w)]
    exact (P.injective_fderiv _ _).comp (Q.injective_fderiv l w)
  eq_and_eq k l v w h h' := by
    obtain ⟨hk, hv⟩ := P.eq_and_eq _ _ _ _ h h'
    exact Q.eq_and_eq k l v w hk hv
  preservesAt l x := by
    have hP : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1, P.plug (Q.idx l) q.2) :=
      contDiff_fst.prodMk ((P.contDiff _).comp contDiff_snd)
    have hQ : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1, Q.plug l q.2) :=
      contDiff_fst.prodMk ((Q.contDiff l).comp contDiff_snd)
    exact Manifold.Orientation.PreservesAt.comp (f := fun q : ℝ × ℂ => (q.1, Q.plug l q.2))
      (g := fun q : ℝ × ℂ => (q.1, P.plug (Q.idx l) q.2))
      (P.preservesAt (Q.idx l) (x.1, Q.plug l x.2))
      (Q.preservesAt l x) (hP.differentiable (by simp) _).mdifferentiableAt
      (hQ.differentiable (by simp) _).mdifferentiableAt

end PlugFamily

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n m : ℕ}
  {L : Link (𝓡 3) M n} (T : Tube L) (P : PlugFamily n m)

/-- A solid torus of a family, inside that of its component. -/
def plugMap (k : Fin m) (p : ℝ × ℂ) : M :=
  T (P.idx k) (p.1, P.plug k p.2)

/-- The solid tori of a family are smooth. -/
theorem contMDiff_plugMap (k : Fin m) : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T.plugMap P k) :=
  (T.contMDiff_self _).comp
    (contDiff_fst.prodMk ((P.contDiff k).comp contDiff_snd)).contMDiff

/-- The solid tori of a family have injective differentials. -/
theorem mfderiv_plugMap_injective (k : Fin m) (p : ℝ × ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T.plugMap P k) p) := by
  have hd : HasFDerivAt (fun p : ℝ × ℂ => (p.1, P.plug k p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((fderiv ℝ (P.plug k) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
    hasFDerivAt_fst.prodMk
      (((P.contDiff k).differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd)
  change Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
    (T (P.idx k) ∘ fun p : ℝ × ℂ => (p.1, P.plug k p.2)) p)
  rw [mfderiv_comp p ((T.contMDiff_self _).mdifferentiableAt (by simp))
    (hd.differentiableAt.mdifferentiableAt), mfderiv_eq_fderiv, hd.fderiv]
  refine (T.mfderiv_self_injective _ _).comp ?_
  intro u v huv
  have huv' : ((u.1, fderiv ℝ (P.plug k) p.2 u.2) : ℝ × ℂ) =
      (v.1, fderiv ℝ (P.plug k) p.2 v.2) := huv
  exact Prod.ext (Prod.mk.inj huv').1 (P.injective_fderiv k p.2 (Prod.mk.inj huv').2)

/-- Points of the solid tori of a family coincide only trivially. -/
theorem plugMap_injective {k l : Fin m} {s t : ℝ} {v w : ℂ}
    (h : T.plugMap P k (s, v) = T.plugMap P l (t, w)) :
    k = l ∧ v = w ∧ ∃ j : ℤ, s - t = j * (2 * Real.pi) := by
  obtain ⟨hi, hz, hm⟩ := T.injective h
  obtain ⟨hk, hv⟩ := P.eq_and_eq k l v w hi hz
  exact ⟨hk, hv, hm⟩

/-- The link of the cores of a family. -/
def plugLink : Link (𝓡 3) M m where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun k t := T.plugMap P k (t, 0)
  contMDiff' _ := (T.contMDiff_plugMap P _).comp (contDiff_id.prodMk contDiff_const).contMDiff
  periodic' _ t := T.periodic _ t _
  mfderiv_ne_zero' k t :=
    mfderiv_comp_ne_zero (T.contMDiff (P.idx k)) (hasDerivAt_id t)
      (hasDerivAt_const t (P.plug k 0)) (Or.inl one_ne_zero) (T.mfderiv_injective _ _)
  injective' _ _ _ _ h := ⟨(T.plugMap_injective P h).1, (T.plugMap_injective P h).2.2⟩

/-- The tube of a family inside the solid tori of the tube. -/
def plugTube : Tube (T.plugLink P) where
  toFun := T.plugMap P
  contMDiff' k := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact T.contMDiff_plugMap P k
  periodic' k t w := T.periodic _ t _
  mfderiv_injective' k p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact T.mfderiv_plugMap_injective P k p
  injective' _ _ _ _ _ _ h := T.plugMap_injective P h
  core' _ _ := rfl

/-- The points of the tube of a family. -/
theorem plugTube_apply (k : Fin m) (t : ℝ) (w : ℂ) :
    T.plugTube P k (t, w) = T (P.idx k) (t, P.plug k w) :=
  rfl

/-- The tube of a family preserves orientation when the tube does. -/
theorem PlugFamily.preservesOrientation [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) : (T.plugTube P).PreservesOrientation o := fun k x =>
  (hT _ _).comp (P.preservesAt k x) ((T.contMDiff_self _).mdifferentiableAt (by simp))
    ((contDiff_fst.prodMk ((P.contDiff k).comp contDiff_snd)).differentiable
      (by simp) x).mdifferentiableAt

/-- **Real holes give the cable**: a family with `a i` real holes over each component has a link
equivalent to the cable, after the identification of the numbers of components. -/
theorem PlugFamily.equivalent_cableLink (a : Fin n → ℕ) (P : PlugFamily n (∑ i, a i))
    (hreal : ∀ k, (P.plug k 0).im = 0) (hcard : ∀ i, Fintype.card {k // P.idx k = i} = a i) :
    (T.plugLink P).Equivalent (T.cableLink a) := by
  classical
  let pos : Fin (∑ i, a i) → ℝ := fun k => (P.plug k 0).re
  have hpos : ∀ k, P.plug k 0 = (pos k : ℂ) := fun k =>
    Complex.ext (Complex.ofReal_re _).symm (by rw [hreal, Complex.ofReal_im])
  have hinj : ∀ k l, P.idx k = P.idx l → pos k = pos l → k = l := fun k l h h' =>
    (P.eq_and_eq k l 0 0 h (by rw [hpos, hpos, h'])).1
  -- sort the holes over each component
  let K : ∀ i, Finset ℝ := fun i => (Finset.univ.filter fun k => P.idx k = i).image pos
  have hK : ∀ i, (K i).card = a i := fun i => by
    rw [Finset.card_image_of_injOn fun k hk l hl h => hinj k l
      ((Finset.mem_filter.1 hk).2.trans (Finset.mem_filter.1 hl).2.symm) h, ← hcard i,
      Fintype.card_subtype]
  have hmem : ∀ (i : Fin n) (j : Fin (a i)), ∃ k, P.idx k = i ∧
      pos k = (K i).orderEmbOfFin (hK i) j := fun i j => by
    obtain ⟨k, hk, h⟩ := Finset.mem_image.1 ((K i).orderEmbOfFin_mem (hK i) j)
    exact ⟨k, (Finset.mem_filter.1 hk).2, h⟩
  choose sel hsel₁ hsel₂ using hmem
  let σf : Fin (∑ i, a i) → Fin (∑ i, a i) := fun c =>
    sel (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2
  have hσf : ∀ i j, σf (finSigmaFinEquiv ⟨i, j⟩) = sel i j := fun i j =>
    congrArg (fun u : Σ i, Fin (a i) => sel u.1 u.2) (finSigmaFinEquiv.symm_apply_apply ⟨i, j⟩)
  have hσinj : Function.Injective σf := fun c c' h => by
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective c
    obtain ⟨⟨i', j'⟩, rfl⟩ := finSigmaFinEquiv.surjective c'
    rw [hσf, hσf] at h
    obtain rfl : i = i' := (hsel₁ i j).symm.trans ((congrArg P.idx h).trans (hsel₁ i' j'))
    rw [((K i).orderEmbOfFin (hK i)).injective
      ((hsel₂ i j).symm.trans ((congrArg pos h).trans (hsel₂ i j')))]
  let σ : Equiv.Perm (Fin (∑ i, a i)) :=
    Equiv.ofBijective σf (Finite.injective_iff_bijective.1 hσinj)
  -- the straight isotopy on the real axis
  let pth : ℝ → ∀ i, Fin (a i) → ℝ := fun s i j => (1 - Real.smoothTransition s) *
    (K i).orderEmbOfFin (hK i) j + Real.smoothTransition s * cableCentre (a i) j
  have hmono : ∀ s i, StrictMono (pth s i) := fun s i j j' h => by
    have h₁ := ((K i).orderEmbOfFin (hK i)).strictMono h
    have h₂ : cableCentre (a i) j < cableCentre (a i) j' := by
      linarith [cableCentre_add_le h, cableRadius_pos j]
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    simp only [pth]
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]
      linarith
    · nlinarith
  let mv : ℝ → Fin (∑ i, a i) → ℂ := fun s c =>
    ((pth s (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2 : ℝ) : ℂ)
  let F : ℝ → Link (𝓡 3) M (∑ i, a i) := fun s =>
    { isManifold := L.isManifold
      t2Space := L.t2Space
      toFun := fun c t => T (finSigmaFinEquiv.symm c).1 (t, mv s c)
      contMDiff' := fun _ => (T.contMDiff_self _).comp
        (contDiff_id.prodMk contDiff_const).contMDiff
      periodic' := fun _ t => T.periodic _ t _
      mfderiv_ne_zero' := fun c t => mfderiv_comp_ne_zero (T.contMDiff _) (hasDerivAt_id t)
        (hasDerivAt_const t (mv s c)) (Or.inl one_ne_zero) (T.mfderiv_injective _ _)
      injective' := fun c c' u v h => by
        obtain ⟨hi, hz, hm⟩ := T.injective h
        refine ⟨finSigmaFinEquiv.symm.injective ?_, hm⟩
        simp only [mv, Complex.ofReal_inj] at hz
        rcases hc : finSigmaFinEquiv.symm c with ⟨i, j⟩
        rcases hc' : finSigmaFinEquiv.symm c' with ⟨i', j'⟩
        rw [hc, hc'] at hi hz
        change i = i' at hi
        subst hi
        exact congrArg (Sigma.mk i) ((hmono s i).injective hz) }
  refine ⟨σ, F, fun c => ?_, Link.ext fun c t => ?_, Link.ext fun c t => ?_⟩
  · change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      fun p : ℝ × ℝ => T (finSigmaFinEquiv.symm c).1 (p.2, mv p.1 c)
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2, mv p.1 c) :=
      contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp
        (((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
          contDiff_const).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
            contDiff_const)))
    have h' := (T.contMDiff_self (finSigmaFinEquiv.symm c).1).comp h.contMDiff
    rw [← modelWithCornersSelf_prod]
    erw [chartedSpaceSelf_prod]
    exact h'
  · show T (finSigmaFinEquiv.symm c).1 (t, mv 0 c) = T (P.idx (σf c)) (t, P.plug (σf c) 0)
    rw [hpos]
    simp only [σf, mv, pth, hsel₁, hsel₂, Real.smoothTransition.zero, sub_zero, one_mul, zero_mul,
      add_zero]
  · show T (finSigmaFinEquiv.symm c).1 (t, mv 1 c) =
      T (finSigmaFinEquiv.symm c).1 (t, cablePlug _ (finSigmaFinEquiv.symm c).2 0)
    rw [cablePlug_zero]
    simp [mv, pth]

end Knot.Tube

end
