/-
Direct sums of curve bundles at all vertices of a fixed map.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.SideAction

/-!
# Further summands at all vertices

Let curve bundles at the vertices of a fixed map be summands of others.  The families of their
vectors are those families in the larger bundles for which the other components vanish.

## Main definitions

* `GromovWitten.CurveBundle.sidesInl`: these families of vectors.

## Main results

* `GromovWitten.CurveBundle.sidesMap_sumId_mem_range_zero`: the zeros of a map that is extended by
  the identity.
-/

open Set StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten.CurveBundle

variable {a b : ℕ} {g n : Fin a ⊕ Fin b → ℕ} {ι ι' κ : Fin a ⊕ Fin b → Type} [∀ v, Fintype (ι v)]
  [∀ v, Fintype (ι' v)] [∀ v, Fintype (κ v)] {w : ∀ v, ι v → ℕ} {w' : ∀ v, ι' v → ℕ}
  {u : ∀ v, κ v → ℕ} (V : ∀ v, CurveBundle (g v) (n v) (w v))
  {V' : ∀ v, CurveBundle (g v) (n v) (w' v)} (W : ∀ v, CurveBundle (g v) (n v) (u v))
  (hw : ∀ v i, 0 < w v i) (hw' : ∀ v i, 0 < w' v i) (hu : ∀ v i, 0 < u v i)
  (hg : ∀ v, 2 < 2 * g v + n v)

/-- The vectors of the first summand as vectors of the direct sum. -/
def sidesInl : C((sides V hw hg).Total,
    (sides (fun v => (V v).sum (W v)) (sum_weight_pos hw hu) hg).Total) :=
  sidesMap hw _ hg fun v => (FibreMap.inl (V v) (W v)).total (hg v)

theorem sidesInl_sidesTotal (y : ∀ v, (V v).Total) : sidesInl V W hw hu hg (sidesTotal V hw hg y) =
    sidesTotal _ _ hg fun v => (FibreMap.inl (V v) (W v)).total (hg v) (y v) :=
  sidesMap_sidesTotal ..

theorem sidesFst_sidesInl (x : (sides V hw hg).Total) :
    sidesFst V W hw hu hg (sidesInl V W hw hu hg x) = x := by
  obtain ⟨y, rfl⟩ := (sidesTotal V hw hg).surjective x
  rw [sidesInl_sidesTotal, sidesMap_sidesTotal]
  refine congrArg (sidesTotal V hw hg) (funext fun v => ?_)
  obtain ⟨C, y, hy⟩ := (y v).exists_mk
  rw [← hy]
  rfl

theorem sidesInl_act {k : ∀ v, ι v → ℤ} {l : ∀ v, κ v → ℤ} (A : ∀ v, (V v).TorusAction (k v))
    (A' : ∀ v, (W v).TorusAction (l v)) (t : ℂˣ) (x : (sides V hw hg).Total) :
    sidesInl V W hw hu hg ((torusAction hw hg A).act t x) =
      (torusAction _ hg fun v => (A v).sum (A' v)).act t (sidesInl V W hw hu hg x) := by
  refine sidesMap_torusAction _ _ _ _ _ (fun v y => ?_) x
  obtain ⟨C, y, rfl⟩ := y.exists_mk
  exact congrArg Total.mk (Prod.ext rfl (map_zero ((A' v).act C t)).symm)

theorem sidesInl_zero (c : (∀ i, SmallModuli (g (.inl i)) (n (.inl i))) ×
    ∀ i, SmallModuli (g (.inr i)) (n (.inr i))) :
    sidesInl V W hw hu hg ((sides V hw hg).zero c) =
      (sides _ (sum_weight_pos hw hu) hg).zero c := by
  obtain ⟨x, rfl⟩ := VertexChart.surjective_toSmallSides g n c
  rw [zero_toSmallSides, zero_toSmallSides, sidesInl_sidesTotal]
  refine congrArg (sidesTotal _ _ hg) (funext fun v => ?_)
  obtain ⟨C, hC⟩ := Quot.exists_rep (x v)
  rw [← hC]
  rfl

theorem stabilizerCard_sidesInl (x : (sides V hw hg).Total) :
    (sides _ (sum_weight_pos hw hu) hg).stabilizerCard (sidesInl V W hw hu hg x) =
      (sides V hw hg).stabilizerCard x := by
  obtain ⟨y, rfl⟩ := (sidesTotal V hw hg).surjective x
  rw [sidesInl_sidesTotal, stabilizerCard_sidesTotal, stabilizerCard_sidesTotal]
  exact Finset.prod_congr rfl fun v _ => FibreMap.stabilizerCard_inl (hg v) (y v)

variable {V}

/-- **The zeros of a map that is extended by the identity** are those of the map. -/
theorem sidesMap_sumId_mem_range_zero (f : ∀ v, (V v).FibreMap (V' v))
    {x : (sides (fun v => (V v).sum (W v)) (sum_weight_pos hw hu) hg).Total} :
    sidesMap _ (sum_weight_pos hw' hu) hg (fun v => ((f v).sumId (W v)).total (hg v)) x ∈
        range (sides _ (sum_weight_pos hw' hu) hg).zero ↔
      ∃ y, sidesInl V W hw hu hg y = x ∧
        sidesMap hw hw' hg (fun v => (f v).total (hg v)) y ∈ range (sides V' hw' hg).zero := by
  obtain ⟨x, rfl⟩ := (sidesTotal _ (sum_weight_pos hw hu) hg).surjective x
  rw [sidesMap_sidesTotal, sidesTotal_mem_range_zero, (sidesTotal V hw hg).surjective.exists]
  simp only [sidesInl_sidesTotal, sidesMap_sidesTotal, sidesTotal_mem_range_zero,
    (sidesTotal _ (sum_weight_pos hw hu) hg).injective.eq_iff]
  constructor
  · intro h
    refine ⟨fun v => Total.fst (x v), funext fun v => ?_, fun v => ?_⟩
    all_goals
      obtain ⟨C, y, hy⟩ := (x v).exists_mk
      have h1 := h v
      beta_reduce
      rw [← hy] at h1 ⊢
      have h2 := Prod.ext_iff.1 (Total.mk_mem_range_zeroSection.1 h1)
    · exact congrArg Total.mk (Prod.ext rfl h2.2.symm)
    · exact Total.mk_mem_range_zeroSection.2 h2.1
  · rintro ⟨y, rfl, h⟩ v
    obtain ⟨C, y, hy⟩ := (y v).exists_mk
    have h1 := h v
    beta_reduce
    rw [← hy] at h1 ⊢
    exact Total.mk_mem_range_zeroSection.2 (Prod.ext (Total.mk_mem_range_zeroSection.1 h1) rfl)

end GromovWitten.CurveBundle
