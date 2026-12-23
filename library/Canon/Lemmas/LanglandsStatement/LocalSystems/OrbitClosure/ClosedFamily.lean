/-
Closed families of local systems, as seen on one cover and on all families.
-/
import Canon.Lemmas.AffineGroup.Torsor.Generation
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Cover

/-!
# Closed families on all families

A framed family of local systems is closed if its isomorphisms with another family are a closed
subscheme of the frames of the other one. If this is so for a smooth cover of the stack of local
systems, then it is so for all families.

* `AlgHom.exists_pushout`: pushouts of algebras.
* `ClassicalLanglands.BunG.TwoChartTorsor.IsClosedFamily.of_isSmoothCover`: closed families are
  closed over all families.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

section Pushout

variable {k A B P : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [CommRing P] [Algebra k P]

/-- **Two maps of algebras have a pushout.** If the second one is faithfully flat, then a subalgebra
that contains the base is everything if it is so after the base change. -/
theorem AlgHom.exists_pushout (f : P →ₐ[k] A) (g : P →ₐ[k] B) :
    ∃ (Z : Type u) (_ : CommRing Z) (_ : Algebra k Z) (a : A →ₐ[k] Z) (b : B →ₐ[k] Z),
      a.comp f = b.comp g ∧ a.range ⊔ b.range = ⊤ ∧
        (∀ {C : Type u} [CommRing C] [Algebra k C] (a' : A →ₐ[k] C) (b' : B →ₐ[k] C),
          a'.comp f = b'.comp g → ∃ s : Z →ₐ[k] C, s.comp a = a' ∧ s.comp b = b') ∧
        (g.toRingHom.FaithfullyFlat → ∀ S : Subalgebra k A, f.range ≤ S →
          a.range ≤ S.map a ⊔ b.range → S = ⊤) := by
  let _ : Algebra P A := f.toRingHom.toAlgebra
  have : IsScalarTower k P A := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  let _ : Algebra P B := g.toRingHom.toAlgebra
  have : IsScalarTower k P B := .of_algebraMap_eq fun x ↦ (g.commutes x).symm
  let a : A →ₐ[k] B ⊗[P] A := Algebra.TensorProduct.includeRight.restrictScalars k
  let b : B →ₐ[k] B ⊗[P] A := Algebra.TensorProduct.includeLeft
  have hab (x : A) (y : B) : y ⊗ₜ[P] x = b y * a x := by
    simp [a, b, Algebra.TensorProduct.tmul_mul_tmul]
  refine ⟨B ⊗[P] A, inferInstance, inferInstance, a, b, AlgHom.ext fun x ↦ ?_, ?_, ?_, ?_⟩
  · exact (Algebra.TensorProduct.includeRight (R := P) (A := B) (B := A)).commutes x
  · refine eq_top_iff.2 fun z _ ↦ ?_
    induction z with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | tmul y x =>
      rw [hab]
      exact mul_mem (le_sup_right (b := b.range) ⟨y, rfl⟩) (le_sup_left (a := a.range) ⟨x, rfl⟩)
  · intro C _ _ a' b' h
    obtain ⟨s, hs, -⟩ := AlgHom.existsUnique_of_bijective_tensor (AlgHom.id k (B ⊗[P] A))
      Function.bijective_id a b (fun _ ↦ rfl) (fun _ ↦ rfl) a' b' (DFunLike.congr_fun h)
    exact ⟨s, hs⟩
  · intro hg S hS h
    have : Module.FaithfullyFlat P B := hg
    let S' : Subalgebra P A := { S with algebraMap_mem' := fun x ↦ hS ⟨x, rfl⟩ }
    let F : B ⊗[P] S' →ₐ[P] B ⊗[P] A := Algebra.TensorProduct.map (AlgHom.id P B) S'.val
    have hF : Function.Surjective F := by
      suffices S.map a ⊔ b.range ≤ F.range.restrictScalars k by
        intro z
        change z ∈ F.range.restrictScalars k
        induction z with
        | zero => exact zero_mem _
        | add x y hx hy => exact add_mem hx hy
        | tmul y x =>
          rw [hab]
          exact mul_mem (this (le_sup_right (b := b.range) ⟨y, rfl⟩)) (this (h ⟨x, rfl⟩))
      refine sup_le ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨1 ⊗ₜ (⟨x, hx⟩ : S'), rfl⟩
      · rintro _ ⟨y, rfl⟩
        exact ⟨y ⊗ₜ 1, rfl⟩
    have h1 : Function.Surjective S'.val.toLinearMap :=
      (Module.FaithfullyFlat.lTensor_surjective_iff_surjective P B S'.val.toLinearMap).1 hF
    exact eq_top_iff.2 fun x _ ↦ by
      obtain ⟨y, rfl⟩ := h1 x
      exact y.2

end Pushout

namespace ClassicalLanglands.BunG.TwoChartTorsor

open LanglandsStatement.OrbitClosure

variable {k H R B P P' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  [CommRing P] [Algebra k P] [CommRing P'] [Algebra k P'] {C : TwoChartCurve k}
  {F : C.CoordinateFields} {w : C.A →ₐ[k] k} {N : TwoChartTorsor H C B} {DN : N.Connection F}
  {φ : N.FrameAt w} {U : TwoChartTorsor H C P} {DU : U.Connection F} {U' : TwoChartTorsor H C P'}
  {DU' : U'.Connection F}

/-- **Closed families are closed over all families.** -/
theorem IsClosedFamily.of_isSmoothCover (h : IsClosedFamily R DN φ DU) (hU : IsSmoothCover DU) :
    IsClosedFamily R DN φ DU' := by
  intro W' _ _ _ _ β' g' V' DV' u' v' φ' hβ' _ hW' hφ'
  obtain ⟨W, _, _, f, g, V, DV, u, v, -, hf, hW⟩ := hU B N DN
  obtain ⟨W₁, _, _, f₁, g₁, V₁, DV₁, u₁, v₁, -, hf₁, hW₁⟩ := hU P' U' DU'
  obtain ⟨φV, hφ⟩ := u.exists_frame (w := w) (f.comp φ.toAlgHom) fun x ↦
    congrArg f (φ.apply_algebraMap x)
  let _ : Algebra R W := (f.toRingHom.comp (algebraMap R B)).toAlgebra
  have : IsScalarTower k R W := .of_algebraMap_eq fun x ↦ by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply k R B]
    exact (f.commutes x).symm
  have hs : Function.Surjective (coverMap (R := R) v φV) := h (fun _ ↦ rfl) hf.flat hW hφ
  obtain ⟨Z, _, _, a, b, hab, -, -, hZ⟩ := AlgHom.exists_pushout g' f₁
  obtain ⟨Z', _, _, c', b', hcb, hZ', hlift, -⟩ := AlgHom.exists_pushout g g₁
  -- the families over the pushouts
  obtain ⟨VZ, ⟨m⟩⟩ := V'.exists_hom a
  obtain ⟨DZ, hm⟩ := m.exists_carries DV'
  obtain ⟨m₁, hm₁⟩ := u₁.exists_factor hab (m.comp v')
  have hm₁D : m₁.Carries DV₁ DZ := hW₁.carries_left.of_comp hm₁ (hm.comp hW'.carries_right)
  obtain ⟨VZ', ⟨m'⟩⟩ := V.exists_hom c'
  obtain ⟨DZ', hm'⟩ := m'.exists_carries DV
  obtain ⟨m₁', hm₁'⟩ := v₁.exists_factor hcb (m'.comp v)
  have hm₁D' : m₁'.Carries DV₁ DZ' := hW₁.carries_right.of_comp hm₁' (hm'.comp hW.carries_right)
  obtain ⟨c, ⟨hcf, hcg, e, he, he'⟩, -⟩ := hW.existsUnique (m.comp u') (m₁.comp v₁)
    (hm.comp hW'.carries_left) (hm₁D.comp hW₁.carries_right)
  obtain ⟨a', ⟨haβ, hag, e', hE, hE'⟩, -⟩ := hW'.existsUnique (m'.comp u) (m₁'.comp u₁)
    (hm'.comp hW.carries_left) (hm₁D'.comp hW₁.carries_left)
  obtain ⟨s, hsc, hsb⟩ := hlift c b hcg
  obtain ⟨r, hr⟩ := m'.exists_factor hsc.symm e
  have hr₁ : (r.comp m₁').maps = m₁.maps := v₁.maps_eq_of_comp hsb.symm
    (((Hom.maps_comp_congr (e₁ := r) hm₁' rfl).trans
      (Hom.maps_comp_congr (h₁ := v) rfl hr)).trans he')
  have key : s.comp a' = a := by
    refine (hW'.existsUnique (m.comp u') (m.comp v') (hm.comp hW'.carries_left)
      (hm.comp hW'.carries_right)).unique ⟨?_, ?_, r.comp e', ?_, ?_⟩ ⟨rfl, rfl, m, rfl, rfl⟩
    · rw [AlgHom.comp_assoc, haβ, ← AlgHom.comp_assoc, hsc, hcf]
    · rw [AlgHom.comp_assoc, hag, ← AlgHom.comp_assoc, hsb, hab]
    · exact ((Hom.maps_comp_congr (e₁ := r) hE rfl).trans
        (Hom.maps_comp_congr (h₁ := u) rfl hr)).trans he
    · exact ((Hom.maps_comp_congr (e₁ := r) hE' rfl).trans
        (Hom.maps_comp_congr (h₁ := u₁) rfl hr₁)).trans hm₁
  -- the functions that come from the frames
  obtain ⟨φZ, hφZ⟩ := m.exists_frame (w := w) (a.comp φ'.toAlgHom) fun x ↦
    congrArg a (φ'.apply_algebraMap x)
  have heφ : e.CarriesFrame φV φZ := u.carriesFrame_of_apply fun x ↦ by
    have hx : e.map (u.map x) = m.map (u'.map x) := DFunLike.congr_fun (congrArg (·.2.2) he) x
    rw [hx, hφZ, hφ, AlgHom.comp_apply, hφ']
    exact (DFunLike.congr_fun hcf _).symm
  let S : Subalgebra k W' := ((coverMap (R := R) v' φ').restrictScalars k).range
  have hS (t : R) (x : U'.P.A) : algebraMap R W' t * φ'.toAlgHom (v'.map x) ∈ S := ⟨t ⊗ₜ x, rfl⟩
  have hT (y : V₁.P.A) : φZ.toAlgHom (m₁.map y) ∈ S.map a ⊔ b.range := by
    refine u₁.homOverlap.mem_of_forall_mem
      (S := (S.map a ⊔ b.range).comap (φZ.toAlgHom.comp m₁.map)) (fun x ↦ ?_) (fun x ↦ ?_) y
    · have hx : m₁.map (u₁.map x) = m.map (v'.map x) :=
        DFunLike.congr_fun (congrArg (·.2.2) hm₁) x
      refine le_sup_left (a := S.map a) ⟨φ'.toAlgHom (v'.map x), ?_, ?_⟩
      · simpa using hS 1 x
      · exact (hφZ _).symm.trans (congrArg φZ.toAlgHom hx.symm)
    · refine le_sup_right (b := b.range) ⟨valueAt W₁ w x, ?_⟩
      exact ((congrArg φZ.toAlgHom (m₁.map_algebraMap x)).trans
        ((φZ.apply_algebraMap _).trans (valueAt_map w b x))).symm
  have hc (x : W) : c x ∈ S.map a ⊔ b.range := by
    obtain ⟨z, rfl⟩ := hs x
    induction z with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy
    | tmul t x =>
      have h1 : c (f (algebraMap R B t)) = a (algebraMap R W' t) :=
        (DFunLike.congr_fun hcf _).trans (congrArg a (hβ' t))
      have h2 : e.map (v.map x) = m₁.map (v₁.map x) :=
        DFunLike.congr_fun (congrArg (·.2.2) he') x
      have h3 : c (coverMap (R := R) v φV (t ⊗ₜ x)) =
          a (algebraMap R W' t) * φZ.toAlgHom (m₁.map (v₁.map x)) := by
        rw [← h1, ← h2, heφ, ← map_mul]
        rfl
      rw [h3]
      exact mul_mem (le_sup_left (a := S.map a) ⟨_, by simpa using hS t 1, rfl⟩) (hT _)
  have hS' : S = ⊤ := by
    refine hZ hf₁ S ?_ ?_
    · rintro _ ⟨x, rfl⟩
      have h1 : φ'.toAlgHom (v'.map (algebraMap (P' ⊗[k] C.A) U'.P.A (x ⊗ₜ 1))) = g' x :=
        (congrArg φ'.toAlgHom (v'.map_algebraMap _)).trans ((φ'.apply_algebraMap _).trans
          ((valueAt_map w g' _).trans (congrArg g' (by rw [valueAt_tmul, map_one, one_smul]))))
      have h2 := hS 1 (algebraMap (P' ⊗[k] C.A) U'.P.A (x ⊗ₜ 1))
      rw [map_one, one_mul, h1] at h2
      exact h2
    · rintro _ ⟨x, rfl⟩
      have h1 : c'.range ⊔ b'.range ≤ (S.map a ⊔ b.range).comap s := by
        refine sup_le ?_ ?_
        · rintro _ ⟨x, rfl⟩
          have hx : s (c' x) = c x := DFunLike.congr_fun hsc x
          exact (congrArg (· ∈ S.map a ⊔ b.range) hx).mpr (hc x)
        · rintro _ ⟨x, rfl⟩
          exact le_sup_right (b := b.range) ⟨x, (DFunLike.congr_fun hsb x).symm⟩
      exact DFunLike.congr_fun key x ▸ h1 (hZ' ▸ Algebra.mem_top)
  intro x
  have hx : x ∈ S := hS' ▸ Algebra.mem_top
  exact hx

end ClassicalLanglands.BunG.TwoChartTorsor
