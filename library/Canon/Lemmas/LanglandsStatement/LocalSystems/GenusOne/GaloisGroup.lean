/-
The Galois group of a torsor with connection.
-/
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Along
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Horizontal
import Canon.Lemmas.RingTheory.Derivation.SimpleModulo
import Canon.Lemmas.SatakeTheory.Parabolic.Attractor
import Canon.Lemmas.StatementNotions.HopfHomomorphism

/-!
# The Galois group of a torsor with connection

Let a derivation of a torsor under `Spec H` be equivariant, and simple on the quotient by an ideal.
The points of the group that keep the closed subscheme of the ideal are those of a closed subgroup.
If the subscheme is faithfully flat over the base, it is a torsor under this group.

* `HopfAlgebra.AffineTorsor.IsReduction`
* `HopfAlgebra.AffineTorsor.exists_isReduction`
* `HopfAlgebra.AffineTorsor.IsReduction.exists_homAlong`
-/

noncomputable section

open TensorProduct WithConv
open Algebra.TensorProduct (includeLeft includeRight)
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {P : AffineTorsor k H B} {J : Ideal P.A} {I : Ideal H}

variable (P J I) in
/-- The points of `Spec H` that move a point at which an ideal of a torsor vanishes to another one
are those at which an ideal of `H` vanishes. -/
def IsReduction : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra k S] (x : P.A →ₐ[k] S) (g : WithConv (H →ₐ[k] S)),
    (∀ a ∈ J, x a = 0) →
      ((∀ h ∈ I, g.ofConv h = 0) ↔ ∀ a ∈ J, P.isAlgebraCoaction.act x g a = 0)

/-- **The Galois group** of a quotient of a torsor on which a connection is simple. -/
theorem exists_isReduction {δ : Derivation k P.A P.A}
    (hδ : P.coaction.IsEquivariant P.coaction δ.toLinearMap) (hJ : δ.IsSimpleModulo J) :
    ∃ I, P.IsReduction J I := by
  let q : P.A →ₐ[k] P.A ⧸ J := Ideal.Quotient.mkₐ k J
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective k J
  let D : Derivation k (P.A ⧸ J) (P.A ⧸ J) := .liftOfSurjective hq (d := δ) fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (hJ.mem a (Ideal.Quotient.eq_zero_iff_mem.1 ha))
  have hD (a : P.A) : D (q a) = q (δ a) := Derivation.liftOfSurjective_apply hq _ a
  let x₀ : P.A →ₐ[k] H ⊗[k] (P.A ⧸ J) := includeRight.comp q
  let g₀ : WithConv (H →ₐ[k] H ⊗[k] (P.A ⧸ J)) := toConv includeLeft
  let y₀ := P.isAlgebraCoaction.act x₀ g₀
  have hy (a : P.A) : baseDerivation H D (y₀ a) = y₀ (δ a) := by
    rw [P.isAlgebraCoaction.act_apply, P.isAlgebraCoaction.act_apply,
      show P.coaction.coact (δ a) = _ from (hδ.apply a).symm]
    induction P.coaction.coact a with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul b c => simp [x₀, g₀, hD]
  have h := LanglandsStatement.OrbitClosure.le_map_comap_of_stable
    (hJ.isSimple hq (Ideal.Quotient.mkₐ_ker k J) hD) fun s =>
      (baseDerivation H D).mem_map_of_forall_mem (f := y₀) (I := J) fun a ha =>
        (hy a).symm ▸ Ideal.mem_map_of_mem y₀ (hJ.mem a ha)
  refine ⟨(J.map y₀).comap (algebraMap H (H ⊗[k] (P.A ⧸ J))), fun S _ _ x g hx => ?_⟩
  let u : H ⊗[k] (P.A ⧸ J) →ₐ[k] S :=
    Algebra.TensorProduct.lift g.ofConv (Ideal.Quotient.liftₐ J x hx) fun _ _ => Commute.all _ _
  have hug (h : H) : u (h ⊗ₜ 1) = g.ofConv h := by simp [u]
  have hu : u.comp y₀ = P.isAlgebraCoaction.act x g := by
    refine (P.isAlgebraCoaction.comp_act u x₀ g₀).trans ?_
    rw [show u.comp x₀ = x from AlgHom.ext fun a => by simp [u, x₀, q]; rfl,
      show toConv (u.comp g₀.ofConv) = g from ofConv_injective (AlgHom.ext hug)]
  rw [← hu]
  refine ⟨fun hg a ha => ?_, fun hg a ha => (hug a).symm.trans ?_⟩
  · exact (Ideal.map_le_iff_le_comap (f := algebraMap H _) (K := RingHom.ker u)).2
      (fun a ha => (hug a).trans (hg a ha)) (h (Ideal.mem_map_of_mem y₀ ha))
  · exact (Ideal.map_le_iff_le_comap (K := RingHom.ker u)).2 hg ha

/-- Points of an ideal of functions on a group with values in an algebra are tested on a torsor. -/
theorem IsReduction.forall_iff (h : P.IsReduction J I) (hJ : J ≠ ⊤) {S : Type u} [CommRing S]
    [Algebra k S] {x : P.A →ₐ[k] S ⊗[k] (P.A ⧸ J)} (hx : ∀ a ∈ J, x a = 0)
    (g : WithConv (H →ₐ[k] S)) : (∀ f ∈ I, g.ofConv f = 0) ↔
      ∀ a ∈ J, P.isAlgebraCoaction.act x (toConv (includeLeft.comp g.ofConv)) a = 0 := by
  have := Ideal.Quotient.nontrivial_iff.2 hJ
  have hinj : Function.Injective (includeLeft : S →ₐ[k] S ⊗[k] (P.A ⧸ J)) :=
    Algebra.TensorProduct.includeLeft_injective (algebraMap k (P.A ⧸ J)).injective
  refine Iff.trans ?_ (h _ x _ hx)
  exact forall₂_congr fun f _ => (map_eq_zero_iff _ hinj).symm

/-- **The Galois group** is a closed subgroup. -/
theorem IsReduction.isHopfIdeal (h : P.IsReduction J I) (hJ : J ≠ ⊤) : I.IsHopfIdeal k := by
  let x (S : Type u) [CommRing S] [Algebra k S] : P.A →ₐ[k] S ⊗[k] (P.A ⧸ J) :=
    includeRight.comp (Ideal.Quotient.mkₐ k J)
  have hx (S : Type u) [CommRing S] [Algebra k S] : ∀ a ∈ J, x S a = 0 := fun a ha => by
    simp [x, Ideal.Quotient.eq_zero_iff_mem.2 ha]
  have h1 (S : Type u) [CommRing S] [Algebra k S] :
      toConv ((includeLeft : S →ₐ[k] S ⊗[k] (P.A ⧸ J)).comp
        (1 : WithConv (H →ₐ[k] S)).ofConv) = 1 :=
    ofConv_injective (AlgHom.ext fun f => by simp)
  have hmul {S : Type u} [CommRing S] [Algebra k S] (g g' : WithConv (H →ₐ[k] S)) :
      toConv ((includeLeft : S →ₐ[k] S ⊗[k] (P.A ⧸ J)).comp (g * g').ofConv) =
        toConv (includeLeft.comp g.ofConv) * toConv (includeLeft.comp g'.ofConv) :=
    ofConv_injective (AlgHom.comp_convMul_distrib _ g g')
  refine SatakeTheory.Parabolic.isHopfIdeal_of_points I (fun f hf => ?_)
    (fun S _ _ g g' hg hg' => ?_) fun S _ _ g hg => ?_
  · simpa using (h.forall_iff hJ (hx k) 1).2
      (by rw [h1, P.isAlgebraCoaction.act_one]; exact hx k) f hf
  · refine (h.forall_iff hJ (hx S) _).2 ?_
    rw [Units.val_mul, hmul, ← P.isAlgebraCoaction.act_act]
    exact (h.forall_iff hJ ((h.forall_iff hJ (hx S) _).1 hg) _).1 hg'
  · refine (h.forall_iff hJ ((h.forall_iff hJ (hx S) _).1 hg) _).2 ?_
    rw [P.isAlgebraCoaction.act_act, ← hmul, Units.mul_inv, h1, P.isAlgebraCoaction.act_one]
    exact hx S

/-- The Galois group is determined by the ideal. -/
theorem IsReduction.le {I' : Ideal H} (h : P.IsReduction J I) (h' : P.IsReduction J I')
    (hJ : J ≠ ⊤) : I ≤ I' := fun f hf => by
  have hx : ∀ a ∈ J, (includeRight : _ →ₐ[k] (H ⧸ I') ⊗[k] (P.A ⧸ J)).comp
      (Ideal.Quotient.mkₐ k J) a = 0 := fun a ha => by simp [Ideal.Quotient.eq_zero_iff_mem.2 ha]
  refine Ideal.Quotient.eq_zero_iff_mem.1 ((h.forall_iff hJ hx (toConv (Ideal.Quotient.mkₐ k I'))).2
    ((h'.forall_iff hJ hx _).1 fun f hf => Ideal.Quotient.eq_zero_iff_mem.2 hf) f hf)

/-- The Galois group of a part of a torsor is that of the torsor. -/
theorem IsReduction.of_hom {B' : Type u} [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'}
    {P' : AffineTorsor k H B'} {ι : Hom ψ P P'} {J' : Ideal P'.A}
    (h : P.IsReduction (J'.comap ι.toAlgHom) I)
    (hJ : J' ≤ (J'.comap ι.toAlgHom).map ι.toAlgHom) : P'.IsReduction J' I := by
  refine fun S _ _ x g hx => (h S (x.comp ι.toAlgHom) g fun a ha => hx _ ha).trans ?_
  rw [← P.isAlgebraCoaction.act_comp_of_isEquivariant P'.isAlgebraCoaction ι.isEquivariant]
  exact ⟨fun h a ha => hJ.trans ((Ideal.map_le_iff_le_comap
    (K := RingHom.ker (P'.isAlgebraCoaction.act x g))).2 h) ha, fun h a ha => h _ ha⟩

/-- **The reduction to the Galois group.** -/
theorem IsReduction.exists_homAlong {M : Type u} [CommRing M] [HopfAlgebra k M] {π : H →ₐc[k] M}
    (hπ : Function.Surjective π) (h : P.IsReduction J (RingHom.ker π))
    (hf : Module.FaithfullyFlat B (P.A ⧸ J)) :
    ∃ (Q : AffineTorsor k M B) (r : LanglandsSpectral.HomAlong π (AlgHom.id k B) P Q),
      Function.Surjective r.toAlgHom ∧ RingHom.ker r.toAlgHom = J := by
  let N := P.A ⧸ J
  let mk : P.A →ₐ[k] N := Ideal.Quotient.mkₐ k J
  have hmk : Function.Surjective mk := Ideal.Quotient.mkₐ_surjective k J
  have hmk0 : ∀ a ∈ J, mk a = 0 := fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 ha
  let F : P.A →ₐ[k] N ⊗[k] M :=
    (Algebra.TensorProduct.map mk (π : H →ₐ[k] M)).comp P.isAlgebraCoaction.algHom
  have hF : ∀ a ∈ J, F a = 0 := by
    have : F = P.isAlgebraCoaction.act (includeLeft.comp mk)
        (toConv (includeRight.comp (π : H →ₐ[k] M))) := by
      refine congrArg (AlgHom.comp · P.isAlgebraCoaction.algHom) ?_
      exact Algebra.TensorProduct.ext' fun a b => by simp
    rw [this]
    refine (h _ _ _ fun a ha => ?_).1 fun f hf => ?_
    · simp [hmk0 a ha]
    · simp [show π f = 0 from hf]
  let ρ : N →ₐ[k] N ⊗[k] M := Ideal.Quotient.liftₐ J F hF
  have hρ (a : P.A) : ρ (mk a) = Algebra.TensorProduct.map mk (π : H →ₐ[k] M)
      (P.coaction.coact a) := rfl
  have hlaw := RightComodule.laws_apply_of_intertwine
    (StatementNotions.corestrict (π : H →ₗc[k] M) P.coaction) mk.toLinearMap ρ.toLinearMap
    (LinearMap.ext fun a => (LinearMap.congr_fun (LinearMap.rTensor_comp_lTensor _ mk.toLinearMap
      (π : H →ₐ[k] M).toLinearMap) (P.coaction.coact a)).trans (hρ a).symm)
  let R : RightComodule k M N := .ofAlgHom ρ
    (LinearMap.ext fun x => by obtain ⟨a, rfl⟩ := hmk x; exact (hlaw a).1)
    (LinearMap.ext fun x => by obtain ⟨a, rfl⟩ := hmk x; exact (hlaw a).2)
  have hR : R.IsAlgebraCoaction := RightComodule.isAlgebraCoaction_ofAlgHom _ _
  have hinv : R.IsInvariantOver B := fun b => RightComodule.mem_invariants.2 <| by
    refine (congrArg (Algebra.TensorProduct.map mk (π : H →ₐ[k] M))
      (RightComodule.mem_invariants.1 (P.isTorsor.isInvariantOver b))).trans ?_
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl
  let x₀ : N →ₐ[k] N ⊗[B] N := (includeLeft : N →ₐ[B] N ⊗[B] N).restrictScalars k
  let y₀ : N →ₐ[k] N ⊗[B] N := (includeRight : N →ₐ[B] N ⊗[B] N).restrictScalars k
  have hxy (b : B) : x₀.comp mk (algebraMap B P.A b) = y₀.comp mk (algebraMap B P.A b) :=
    ((includeLeft : N →ₐ[B] N ⊗[B] N).commutes b).trans
      ((includeRight : N →ₐ[B] N ⊗[B] N).commutes b).symm
  let g := P.isTorsor.translation (x₀.comp mk) (y₀.comp mk) hxy
  have hg : P.isAlgebraCoaction.act (x₀.comp mk) g = y₀.comp mk := P.isTorsor.act_translation _ _ _
  have hg0 : ∀ f ∈ RingHom.ker π, g.ofConv f = 0 :=
    (h _ (x₀.comp mk) g fun a ha => by simp [hmk0 a ha]).2 fun a ha => by rw [hg]; simp [hmk0 a ha]
  let g' : M →ₐ[k] N ⊗[B] N := AlgHom.liftOfSurjective (π : H →ₐ[k] M) hπ g.ofConv hg0
  have hg' (f : H) : g' (π f) = g.ofConv f :=
    AlgHom.liftOfSurjective_apply (π : H →ₐ[k] M) hπ g.ofConv hg0 f
  let Ψ : N ⊗[k] M →ₐ[k] N ⊗[B] N := Algebra.TensorProduct.lift x₀ g' fun _ _ => Commute.all _ _
  have hΨ : Ψ.comp ((hR.relShear hinv).restrictScalars k) = AlgHom.id k _ := by
    refine RightComodule.IsAlgebraCoaction.algHom_relTensor_ext (fun n => ?_) fun n => ?_
    · simp [Ψ, x₀, hR.coact_one]
    · obtain ⟨a, rfl⟩ := hmk n
      refine Eq.trans ?_ (DFunLike.congr_fun hg a)
      rw [P.isAlgebraCoaction.act_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        hR.relShear_tmul, ← Algebra.TensorProduct.one_def, one_mul]
      refine (congrArg Ψ (hρ a)).trans ?_
      induction P.coaction.coact a with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul b f => simp [Ψ, hg']
  have hmap : Function.Surjective (Algebra.TensorProduct.map mk (π : H →ₐ[k] M)) :=
    TensorProduct.map_surjective hmk hπ
  have hs : Function.Surjective (hR.relShear hinv) := fun z => by
    obtain ⟨w, rfl⟩ := hmap z
    obtain ⟨v, rfl⟩ := P.isTorsor.bijective_relShear.2 w
    induction v with
    | zero => exact ⟨0, by simp⟩
    | add u v hu hv =>
      obtain ⟨a, ha⟩ := hu
      obtain ⟨b, hb⟩ := hv
      exact ⟨a + b, by rw [map_add, map_add, map_add, ha, hb]⟩
    | tmul a b =>
      refine ⟨mk a ⊗ₜ mk b, ?_⟩
      rw [hR.relShear_tmul, P.isAlgebraCoaction.relShear_tmul, map_mul,
        Algebra.TensorProduct.map_tmul, map_one]
      exact congrArg _ (hρ b)
  refine ⟨⟨N, R, hR, ⟨hinv, hf, Function.LeftInverse.injective fun z => DFunLike.congr_fun hΨ z,
    hs⟩⟩, ⟨mk, hρ, fun b => rfl⟩, hmk, Ideal.Quotient.mkₐ_ker k J⟩

end HopfAlgebra.AffineTorsor
