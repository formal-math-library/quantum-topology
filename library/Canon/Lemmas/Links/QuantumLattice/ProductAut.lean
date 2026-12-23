/-
Infinite products of commuting local automorphisms of a quasi-local algebra.
-/
import Canon.Lemmas.Checks.Quantum.Completion
import Canon.Lemmas.Quantum.Lattice.DressedEmbedding
import Canon.Lemmas.Quantum.Lattice.TwoDim.RegionAut
import Canon.Quantum.Lattice.PlanarPath

/-!
# Infinite products of commuting local automorphisms

Unitaries of disjoint finite volumes, infinitely many of them, give an automorphism of the
quasi-local algebra that is inner on every finite volume.

* `Published.QuantumLattice.exists_blockHom`: these automorphisms form a group.
* `Published.QuantumLattice.exists_siteHom`: products of automorphisms of the single sites.
* `Published.QuantumLattice.exists_norm_conj_sub_le`: far away inner automorphisms do nothing.
-/

namespace Published.QuantumLattice

open Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Γ Γ' : Set V}

/-- The automorphisms of a region are those supported in it. -/
theorem isAutOn_iff {hι : IsQuasiLocalAlgebra d ι} {e : A ≃⋆ₐ[ℂ] A} :
    hι.IsAutOn Γ e ↔ e ∈ hι.supportedAut Γ := by
  refine ⟨fun h => ⟨h.2, fun a ha => ⟨h.1.subset ⟨a, ha, rfl⟩, ?_⟩⟩, fun h => ⟨?_, h.1⟩⟩
  · obtain ⟨b, hb, rfl⟩ := h.1.superset ha
    rwa [StarAlgEquiv.symm_apply_apply]
  · refine Set.Subset.antisymm (Set.image_subset_iff.2 fun a ha => (h.2 a ha).1) fun a ha =>
      ⟨e.symm a, (h.2 a ha).2, e.apply_symm_apply a⟩

/-- The automorphisms of a region are automorphisms of every larger one. -/
theorem isAutOn_mono {hι : IsQuasiLocalAlgebra d ι} (h : Γ ⊆ Γ') {e : A ≃⋆ₐ[ℂ] A}
    (he : hι.IsAutOn Γ e) : hι.IsAutOn Γ' e :=
  isAutOn_iff.2 (hι.supportedAut_mono h (isAutOn_iff.1 he))

/-- A unitary of a region gives an automorphism of the region. -/
theorem isAutOn_conj {hι : IsQuasiLocalAlgebra d ι} {v : unitary A}
    (hv : (v : A) ∈ hι.regionAlgebra Γ) : hι.IsAutOn Γ (Unitary.conjStarAlgAut ℂ A v) := by
  refine isAutOn_iff.2 ⟨fun a ha => ?_, fun a ha => ⟨mul_mem (mul_mem hv ha) (star_mem hv),
    mul_mem (mul_mem (star_mem hv) ha) hv⟩⟩
  rw [Unitary.conjStarAlgAut_apply, (hι.commute_of_mem_regionAlgebra disjoint_compl_right hv ha).eq,
    mul_assoc, Unitary.mul_star_self_of_mem v.2, mul_one]

/-- An automorphism maps inner automorphisms to inner ones. -/
theorem exists_mul_conj (e : A ≃⋆ₐ[ℂ] A) (v : unitary A) :
    ∃ w : unitary A, e * Unitary.conjStarAlgAut ℂ A v = Unitary.conjStarAlgAut ℂ A w * e := by
  refine ⟨⟨e v, Unitary.mem_iff.2 ?_⟩, StarAlgEquiv.ext fun a => ?_⟩
  · rw [← map_star, ← map_mul, ← map_mul, Unitary.star_mul_self_of_mem v.2,
      Unitary.mul_star_self_of_mem v.2, map_one]
    exact ⟨rfl, rfl⟩
  · change e (v * a * star (v : A)) = e v * e a * star (e v)
    rw [map_mul, map_mul, map_star]

/-- If two automorphisms commute, then after an inner automorphism they commute up to an inner
automorphism. -/
theorem exists_conj_mul_comm {e f : A ≃⋆ₐ[ℂ] A} (h : Commute e f) (v : unitary A) :
    ∃ w : unitary A, Unitary.conjStarAlgAut ℂ A v * e * f =
      Unitary.conjStarAlgAut ℂ A w * (f * (Unitary.conjStarAlgAut ℂ A v * e)) := by
  obtain ⟨w, hw⟩ := exists_mul_conj f v
  refine ⟨v * w⁻¹, ?_⟩
  rw [mul_assoc, h.eq, ← mul_assoc f, hw, map_mul, map_inv]
  simp only [mul_assoc, inv_mul_cancel_left]

/-- Sequences of unitaries of given volumes. -/
def blockUnitary (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A) (B : ℕ → Finset V) :
    Subgroup (ℕ → unitary A) where
  carrier := {u | ∀ n, (u n : A) ∈ localRange ι (B n)}
  one_mem' := fun _ => one_mem _
  mul_mem' := fun hu hv n => mul_mem (hu n) (hv n)
  inv_mem' := fun hu n => star_mem (hu n)

/-- **Products over blocks.** Sequences of unitaries of disjoint volumes act on a quasi-local
algebra: on a finite volume by conjugation with the product of enough of them. -/
theorem exists_blockHom (hι : IsQuasiLocalAlgebra d ι) {idx : V → ℕ} {B : ℕ → Finset V}
    (hB : ∀ n, ∀ s ∈ B n, idx s = n) :
    ∃ E : blockUnitary ι B →* (A ≃⋆ₐ[ℂ] A), ∀ u (X : Finset V) (a : VolumeOp d X) (n : ℕ),
      (∀ s ∈ X, idx s < n) →
        E u (ι X a) = (blockProd u.1 n : A) * ι X a * star (blockProd u.1 n : A) := by
  have h : ∀ u : blockUnitary ι B, ∃ e : A ≃⋆ₐ[ℂ] A, ∀ (X : Finset V) (a : VolumeOp d X) (n : ℕ),
      (∀ s ∈ X, idx s < n) →
        e (ι X a) = (blockProd u.1 n : A) * ι X a * star (blockProd u.1 n : A) := fun u => by
    obtain ⟨e, he, -⟩ := Checks.Quantum.existsUnique_isomorphism hι
      (isQuasiLocalAlgebra_dressEmbed hι hB u.2)
    exact ⟨e, fun X a n hX => (he X a).trans (dressEmbed_apply hι hB u.2 a hX)⟩
  choose E hE using h
  have hmul : ∀ (u v : blockUnitary ι B) n,
      blockProd (u * v).1 n = blockProd u.1 n * blockProd v.1 n := fun u v n => by
    induction n with
    | zero => exact (one_mul _).symm
    | succ n ih =>
      have hc : Commute (v.1 n) (blockProd u.1 n) := by
        obtain ⟨b, hb⟩ := blockProd_mem hι u.2 n
        change ι _ b = _ at hb
        refine Subtype.ext ?_
        change (v.1 n : A) * (blockProd u.1 n : A) = (blockProd u.1 n : A) * (v.1 n : A)
        rw [← hb]
        refine commute_blockUnitary hι hB v.2 (fun s hs => ?_) b
        obtain ⟨k, hk, hs⟩ := Finset.mem_biUnion.1 hs
        rw [hB k s hs]
        exact (Finset.mem_range.1 hk).ne
      change u.1 n * v.1 n * blockProd (u * v).1 n =
        u.1 n * blockProd u.1 n * (v.1 n * blockProd v.1 n)
      rw [ih, mul_assoc, ← mul_assoc (v.1 n), hc.eq]
      simp only [mul_assoc]
  refine ⟨MonoidHom.mk' E fun u v => ?_, hE⟩
  refine StarAlgEquiv.ext fun a => DFunLike.congr_fun (hι.hom_ext
    (f := (E (u * v) : A →⋆ₐ[ℂ] A)) (g := ((E u * E v : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A))
    fun X a => ?_) a
  set n := X.sup idx + 1
  have hX : ∀ s ∈ X, idx s < n := fun s hs => Nat.lt_succ_of_le (Finset.le_sup hs)
  set Y := X ∪ (Finset.range n).biUnion B
  have hY : ∀ s ∈ Y, idx s < n := fun s hs => by
    rcases Finset.mem_union.1 hs with hs | hs
    · exact hX s hs
    · obtain ⟨k, hk, hs⟩ := Finset.mem_biUnion.1 hs
      rw [hB k s hs]
      exact Finset.mem_range.1 hk
  have hW := hι.monotone_localRange (show _ ⊆ Y from Finset.subset_union_right)
    (blockProd_mem hι v.2 n)
  obtain ⟨b, hb⟩ : (blockProd v.1 n : A) * ι X a * star (blockProd v.1 n : A) ∈ localRange ι Y :=
    mul_mem (mul_mem hW (hι.monotone_localRange Finset.subset_union_left
      (apply_mem_localRange X a))) (star_mem hW)
  change ι Y b = _ at hb
  change E (u * v) (ι X a) = E u (E v (ι X a))
  rw [hE _ X a n hX, hE _ X a n hX, ← hb, hE _ Y b n hY, hb, hmul]
  simp only [Submonoid.coe_mul, star_mul, mul_assoc]

/-- If the unitaries lie in the algebra of a region, so does the automorphism. -/
theorem blockHom_mem_supportedAut {hι : IsQuasiLocalAlgebra d ι} {idx : V → ℕ} {B : ℕ → Finset V}
    {E : blockUnitary ι B →* (A ≃⋆ₐ[ℂ] A)}
    (hE : ∀ u (X : Finset V) (a : VolumeOp d X) (n : ℕ), (∀ s ∈ X, idx s < n) →
      E u (ι X a) = (blockProd u.1 n : A) * ι X a * star (blockProd u.1 n : A))
    {u : blockUnitary ι B} (hu : ∀ n, (u.1 n : A) ∈ hι.regionAlgebra Γ) :
    E u ∈ hι.supportedAut Γ := by
  have hP : ∀ u : blockUnitary ι B, (∀ n, (u.1 n : A) ∈ hι.regionAlgebra Γ) → ∀ n,
      (blockProd u.1 n : A) ∈ hι.regionAlgebra Γ := fun u hu n => by
    induction n with
    | zero => exact one_mem _
    | succ n ih => exact mul_mem (hu n) ih
  have key : ∀ u : blockUnitary ι B, (∀ n, (u.1 n : A) ∈ hι.regionAlgebra Γ) →
      ∀ a ∈ hι.regionAlgebra Γ, E u a ∈ hι.regionAlgebra Γ := fun u hu a ha => by
    refine hι.map_mem_regionAlgebra (E u : A →⋆ₐ[ℂ] A) (fun X hX b => ?_) ha
    change E u (ι X b) ∈ _
    rw [hE u X b _ fun s hs => Nat.lt_succ_of_le (Finset.le_sup hs)]
    exact mul_mem (mul_mem (hP u hu _) (hι.apply_mem_regionAlgebra hX b)) (star_mem (hP u hu _))
  refine ⟨fun a ha => ?_, fun a ha => ⟨key u hu a ha, ?_⟩⟩
  · refine hι.regionAlgebra_le (C := StarAlgHom.equalizer (E u : A →⋆ₐ[ℂ] A) (StarAlgHom.id ℂ A))
      (isClosed_eq (StarAlgEquiv.isometry (E u)).continuous continuous_id) (fun X hX b => ?_) ha
    change E u (ι X b) = ι X b
    rw [hE u X b _ fun s hs => Nat.lt_succ_of_le (Finset.le_sup hs),
      (hι.commute_of_mem_regionAlgebra disjoint_compl_right (hP u hu _)
        (hι.apply_mem_regionAlgebra hX b)).eq, mul_assoc, Unitary.mul_star_self_of_mem
      (blockProd u.1 _).2, mul_one]
  · have h := key u⁻¹ (fun n => star_mem (hu n)) a ha
    rwa [map_inv] at h

/-- **Products over sites.** Unitary matrices at all sites act on a quasi-local algebra by
automorphisms that map the algebra of every region onto itself. -/
theorem exists_siteHom (hι : IsQuasiLocalAlgebra d ι) :
    ∃ T : (∀ x, Matrix.unitaryGroup (Fin (d x)) ℂ) →* (A ≃⋆ₐ[ℂ] A),
      (∀ w (X : Finset V) (a : VolumeOp d X), T w (ι X a) =
        ι X (productOp (fun x : X => (w x : Matrix (Fin (d x)) (Fin (d x)) ℂ)) * a *
          star (productOp (fun x : X => (w x : Matrix (Fin (d x)) (Fin (d x)) ℂ))))) ∧
      ∀ w (Γ : Set V), (∀ x ∉ Γ, w x = 1) → T w ∈ hι.supportedAut Γ := by
  choose T hT using hι.exists_siteAut
  have hmul : ∀ v w, T (v * w) = T v * T w := fun v w => StarAlgEquiv.ext fun a =>
    DFunLike.congr_fun (hι.hom_ext (f := (T (v * w) : A →⋆ₐ[ℂ] A))
      (g := ((T v * T w : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A)) fun X a => by
        change T (v * w) (ι X a) = T v (T w (ι X a))
        rw [hT, hT, hT, show (productOp fun x : X => (((v * w) x : Matrix.unitaryGroup _ ℂ) :
          Matrix (Fin (d x)) (Fin (d x)) ℂ)) = productOp (fun x : X =>
            (v x : Matrix (Fin (d x)) (Fin (d x)) ℂ)) * productOp (fun x : X =>
            (w x : Matrix (Fin (d x)) (Fin (d x)) ℂ)) from (productOp_mul _ _).symm]
        simp only [star_mul, mul_assoc]) a
  have hpres : ∀ w, ∀ (Γ : Set V), ∀ a ∈ hι.regionAlgebra Γ, T w a ∈ hι.regionAlgebra Γ :=
    fun w Γ a ha => hι.map_mem_regionAlgebra (T w : A →⋆ₐ[ℂ] A) (fun X hX b => by
      change T w (ι X b) ∈ _
      rw [hT]
      exact hι.apply_mem_regionAlgebra hX _) ha
  refine ⟨MonoidHom.mk' T hmul, hT, fun w Γ hw => hι.mem_supportedAut_of_regionPreserving
    (fun Γ a ha => ⟨hpres w Γ a ha, ?_⟩) fun a ha => ?_⟩
  · have h : (MonoidHom.mk' T hmul w).symm = T w⁻¹ := (map_inv (MonoidHom.mk' T hmul) w).symm
    rw [h]
    exact hpres _ Γ a ha
  · refine hι.regionAlgebra_le (C := StarAlgHom.equalizer (T w : A →⋆ₐ[ℂ] A) (StarAlgHom.id ℂ A))
      (isClosed_eq (StarAlgEquiv.isometry (T w)).continuous continuous_id) (fun X hX b => ?_) ha
    change T w (ι X b) = ι X b
    rw [hT, show (productOp fun x : X => (w x : Matrix (Fin (d x)) (Fin (d x)) ℂ)) = 1 from
      (congrArg productOp (funext fun x => by rw [hw x (hX x.2)]; rfl)).trans productOp_one]
    simp

/-- The trivial representation acts trivially. -/
theorem isOnSiteAction_one {n : ℕ} {κ : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
    (hκ : IsQuasiLocalAlgebra (fun _ => n) κ) {G : Type*} [Group G] (Γ : Set V) :
    hκ.IsOnSiteAction (1 : G →* Matrix.unitaryGroup (Fin n) ℂ) Γ fun _ => 1 := fun _ X a => by
  simp [productOp_one]

/-- Far away an inner automorphism does almost nothing. -/
theorem exists_norm_conj_sub_le (hι : IsQuasiLocalAlgebra d ι) (v : unitary A) {ε : ℝ}
    (hε : 0 < ε) : ∃ X : Finset V, ∀ a ∈ hι.regionAlgebra (X : Set V)ᶜ,
      ‖Unitary.conjStarAlgAut ℂ A v a - a‖ ≤ ε * ‖a‖ := by
  obtain ⟨_, ⟨_, ⟨X, rfl⟩, b, rfl⟩, hb⟩ := Metric.mem_closure_iff.1 (hι.dense (v : A)) (ε / 2)
    (half_pos hε)
  refine ⟨X, fun a ha => ?_⟩
  have hc : Commute a (ι X b) := hι.commute_of_mem_regionAlgebra disjoint_compl_left ha
    (hι.apply_mem_regionAlgebra subset_rfl b)
  have h1 : Unitary.conjStarAlgAut ℂ A v a - a =
      (((v : A) - ι X b) * a - a * ((v : A) - ι X b)) * (star v : unitary A) := by
    have h2 : ((v : A) - ι X b) * a - a * ((v : A) - ι X b) = v * a - a * v := by
      rw [sub_mul, mul_sub, hc.eq]
      abel
    rw [h2, sub_mul, Unitary.conjStarAlgAut_apply, mul_assoc a]
    simp
  rw [h1, CStarRing.norm_mul_coe_unitary]
  rw [dist_eq_norm] at hb
  calc ‖((v : A) - ι X b) * a - a * ((v : A) - ι X b)‖
      ≤ ‖(v : A) - ι X b‖ * ‖a‖ + ‖a‖ * ‖(v : A) - ι X b‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ ε * ‖a‖ := by nlinarith [norm_nonneg a]

end Published.QuantumLattice
