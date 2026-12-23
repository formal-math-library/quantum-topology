/-
Colimits of locally finite-dimensional objects of `Rep_q(G)`.
-/
import Canon.QuantumGroup.LusztigRepLocallyFinite
import Canon.Lemmas.QuantumGroup.LusztigRep.LocallyFinite
import Canon.Lemmas.QuantumGroup.LusztigRep.PivotalElement
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Colimits of locally finite-dimensional objects of `Rep_q(G)`

Let `q` be a unit of a field `k`, for instance a root of unity.  The vector space of a colimit of
locally finite-dimensional objects of `Rep_q(G)` is the colimit of the vector spaces: the quantum
group acts on it and it is graded, since both are natural in the objects.

* `hasColimits`: small colimits exist.
* `preservesColimits_underlying`: they are computed on the underlying vector spaces.
* `isColimitOfUnderlying`: a cocone is a colimit if it is one on the underlying vector spaces.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace FurtherNotions.ModuliAlgebra

open QuantumGroup

variable {I : Type u} [Fintype I] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}

variable (G k q) in
/-- The functor from the locally finite-dimensional objects of `Rep_q(G)` to vector spaces. -/
abbrev underlying : LocallyFiniteLusztigRep G k q ⥤ ModuleCat.{u} k :=
  (LusztigRep.isLocallyFiniteDim G k q).ι ⋙ LusztigRep.forget

section Colimit

variable {J : Type u} [Category.{u} J] {K : J ⥤ LocallyFiniteLusztigRep G k q}
  (c : Cocone (K ⋙ underlying G k q))

/-- The linear map from an object of a diagram to the apex of a cocone on its vector spaces. -/
def leg (j : J) : (K.obj j).obj.V →ₗ[k] c.pt :=
  (c.ι.app j).hom

/-- The legs of a cocone are compatible with the maps of the diagram on every vector. -/
theorem leg_map {i j : J} (f : i ⟶ j) (v : (K.obj i).obj.V) :
    leg c j ((K.map f).hom.1 v) = leg c i v :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (c.w f)) v

variable {c} (hc : IsColimit c)

include hc

/-- Two linear maps from a colimit that agree on the diagram are equal. -/
theorem linearMap_ext {M : Type u} [AddCommGroup M] [Module k M] {f g : c.pt →ₗ[k] M}
    (h : ∀ j v, f (leg c j v) = g (leg c j v)) : f = g :=
  ModuleCat.hom_ext_iff.1 (hc.hom_ext (W := ModuleCat.of k M) (f := ModuleCat.ofHom f)
    (f' := ModuleCat.ofHom g) fun j => ModuleCat.hom_ext (LinearMap.ext fun v => h j v))

/-- The vectors that come from the diagram span a colimit. -/
theorem iSup_range_leg : ⨆ j, LinearMap.range (leg c j) = ⊤ := by
  have h : (⨆ j, LinearMap.range (leg c j)).mkQ = 0 := linearMap_ext hc fun j v =>
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_iSup_of_mem j ⟨v, rfl⟩)
  rw [← Submodule.ker_mkQ (⨆ j, LinearMap.range (leg c j)), h, LinearMap.ker_zero]

/-- A property of the vectors of a colimit holds if it holds for the vectors that come from the
diagram and passes to sums. -/
theorem colimit_induction {P : c.pt → Prop} (hP : ∀ j v, P (leg c j v)) (h0 : P 0)
    (hadd : ∀ v w, P v → P w → P (v + w)) (v : c.pt) : P v :=
  Submodule.iSup_induction (fun j => LinearMap.range (leg c j)) (motive := P)
    (iSup_range_leg hc ▸ Submodule.mem_top) (by rintro j _ ⟨v, rfl⟩; exact hP j v) h0 hadd

/-- Endomorphisms of the vector spaces of the objects of `Rep_q(G)` that commute with the
morphisms induce an endomorphism of a colimit of these vector spaces. -/
theorem exists_colimitEnd (a : ∀ X : LusztigRep G k q, Module.End k X.V)
    (ha : ∀ {X Y : LusztigRep G k q} (f : X ⟶ Y), f.1 ∘ₗ a X = a Y ∘ₗ f.1) :
    ∃ b : Module.End k c.pt, ∀ j v, b (leg c j v) = leg c j (a _ v) :=
  ⟨(hc.desc
    { pt := c.pt
      ι := { app := fun j => ModuleCat.ofHom (leg c j ∘ₗ a _)
             naturality := fun _ _ f => ModuleCat.hom_ext (LinearMap.ext fun v =>
               (congrArg (leg c _) (LinearMap.congr_fun (ha (K.map f).hom) v)).symm.trans
                 (leg_map c f (a _ v))) } }).hom,
    fun j v => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hc.fac _ j)) v⟩

/-- The quantum group acts on a colimit of the vector spaces of objects of `Rep_q(G)`. -/
theorem exists_colimitRep : ∃ ρ : RestrictedUq G.latticeDatum k q →ₐ[k] Module.End k c.pt,
    ∀ a j v, ρ a (leg c j v) = leg c j ((K.obj j).obj.ρ a v) := by
  choose b hb using fun a : RestrictedUq G.latticeDatum k q =>
    exists_colimitEnd hc (fun X => X.ρ a) fun f => f.2.1 a
  exact ⟨AlgHom.ofLinearMap
    { toFun := b
      map_add' := fun a a' => linearMap_ext hc fun j v => by
        rw [LinearMap.add_apply, hb, hb, hb, map_add, LinearMap.add_apply, map_add]
      map_smul' := fun r a => linearMap_ext hc fun j v => by
        rw [RingHom.id_apply, LinearMap.smul_apply, hb, hb, map_smul, LinearMap.smul_apply,
          map_smul] }
    (linearMap_ext hc fun j v => by
      change b 1 (leg c j v) = leg c j v
      rw [hb, map_one, Module.End.one_apply])
    fun a a' => linearMap_ext hc fun j v => by
      change b (a * a') (leg c j v) = b a (b a' (leg c j v))
      rw [hb, hb, hb, map_mul, Module.End.mul_apply], hb⟩

omit hc in
/-- Subspaces are independent if for each of them a linear map is the identity on it and vanishes
on the others. -/
theorem iSupIndep_of_proj {ι V : Type*} [AddCommGroup V] [Module k V] {W : ι → Submodule k V}
    (p : ι → Module.End k V) (hp : ∀ x, ∀ v ∈ W x, p x v = v)
    (hp' : ∀ x y, y ≠ x → ∀ v ∈ W y, p x v = 0) : iSupIndep W := fun x =>
  Submodule.disjoint_def.2 fun v hv hv' => by
    have h : (⨆ (y) (_ : y ≠ x), W y) ≤ LinearMap.ker (p x) :=
      iSup₂_le fun y hy w hw => hp' x y hy w hw
    exact (hp x v hv).symm.trans (h hv')

/-- The colimit of the vector spaces of a diagram of locally finite-dimensional objects of
`Rep_q(G)` underlies such an object, so that the legs are morphisms. -/
theorem exists_colimitObj : ∃ (X : LocallyFiniteLusztigRep G k q) (e : c.pt ≃ₗ[k] X.obj.V)
    (f : ∀ j, K.obj j ⟶ X), ∀ j v, (f j).hom.1 v = e (leg c j v) := by
  obtain ⟨ρ, hρ⟩ := exists_colimitRep hc
  choose p hp using fun x : Λ =>
    exists_colimitEnd hc (fun X => X.proj x) fun {X Y} f => X.comp_proj f.2.2 x
  let W : Λ → Submodule k c.pt := fun x => ⨆ j, ((K.obj j).obj.weight x).map (leg c j)
  have hW : ∀ x j v, v ∈ (K.obj j).obj.weight x → leg c j v ∈ W x := fun x j v hv =>
    Submodule.mem_iSup_of_mem j (Submodule.mem_map_of_mem hv)
  have hWind : ∀ (x : Λ) (S : Submodule k c.pt),
      (∀ j, ∀ v ∈ (K.obj j).obj.weight x, leg c j v ∈ S) → W x ≤ S := fun x S h =>
    iSup_le fun j => Submodule.map_le_iff_le_comap.2 (h j)
  have hWsmul : ∀ (x : Λ) (a : RestrictedUq G.latticeDatum k q) (r : k),
      (∀ j, ∀ v ∈ (K.obj j).obj.weight x, (K.obj j).obj.ρ a v = r • v) →
        ∀ v ∈ W x, ρ a v = r • v := fun x a r h v hv =>
    LinearMap.mem_eqLocus.1 (hWind x (LinearMap.eqLocus (ρ a) (LinearMap.lsmul k c.pt r))
      (fun j v hv => by
        rw [LinearMap.mem_eqLocus, hρ, h j v hv, map_smul, LinearMap.lsmul_apply]) hv)
  let X : LusztigRep G k q :=
    { V := c.pt
      ρ := ρ
      weight := W
      iSupIndep_weight := iSupIndep_of_proj p
        (fun x => hWind x (LinearMap.eqLocus (p x) LinearMap.id) fun j v hv => by
          rw [LinearMap.mem_eqLocus, hp, (K.obj j).obj.proj_of_mem hv, LinearMap.id_apply])
        fun x y hy => hWind y (LinearMap.ker (p x)) fun j v hv => by
          rw [LinearMap.mem_ker, hp, (K.obj j).obj.proj_of_mem_of_ne hv hy, map_zero]
      iSup_weight := eq_top_iff.2 fun v _ => colimit_induction hc
        (P := fun v => v ∈ ⨆ x, W x) (fun j v => by
          have h : (⨆ x, (K.obj j).obj.weight x) ≤ (⨆ x, W x).comap (leg c j) :=
            iSup_le fun x w hw => Submodule.mem_iSup_of_mem x (hW x j w hw)
          exact h ((K.obj j).obj.iSup_weight ▸ Submodule.mem_top)) (zero_mem _)
        (fun _ _ => add_mem) v
      K_apply := fun μ x => hWsmul x _ _ fun j => (K.obj j).obj.K_apply μ x
      kBinomial_apply := fun i a t x => hWsmul x _ _ fun j =>
        (K.obj j).obj.kBinomial_apply i a t x
      E_mem := fun i r x => hWind x ((W (x + r • G.root i)).comap _) fun j v hv => by
        rw [Submodule.mem_comap, hρ]
        exact hW _ j _ ((K.obj j).obj.E_mem i r x v hv)
      F_mem := fun i r x => hWind x ((W (x - r • G.root i)).comap _) fun j v hv => by
        rw [Submodule.mem_comap, hρ]
        exact hW _ j _ ((K.obj j).obj.F_mem i r x v hv)
      finite_E := fun i => colimit_induction hc
        (fun j v => ((K.obj j).obj.finite_E i v).subset fun r hr h => hr (by rw [hρ, h, map_zero]))
        (by simp) fun v w hv hw => (hv.union hw).subset fun r hr => by
          by_contra h
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
          exact hr (by rw [map_add, h.1, h.2, add_zero])
      finite_F := fun i => colimit_induction hc
        (fun j v => ((K.obj j).obj.finite_F i v).subset fun r hr h => hr (by rw [hρ, h, map_zero]))
        (by simp) fun v w hv hw => (hv.union hw).subset fun r hr => by
          by_contra h
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
          exact hr (by rw [map_add, h.1, h.2, add_zero]) }
  have hX : LusztigRep.isLocallyFiniteDim G k q X := colimit_induction hc
    (fun j v => by
      obtain ⟨N, hv, hN, hNρ, hNW⟩ := (K.obj j).property v
      refine ⟨N.map (leg c j), Submodule.mem_map_of_mem hv, inferInstance, ?_, ?_⟩
      · rintro a _ ⟨w, hw, rfl⟩
        exact ⟨_, hNρ a w hw, (hρ a j w).symm⟩
      · refine (Submodule.map_mono hNW).trans ?_
        rw [Submodule.map_iSup]
        exact iSup_mono fun x => by
          rintro _ ⟨w, hw, rfl⟩
          exact ⟨⟨w, hw.1, rfl⟩, hW x j w hw.2⟩)
    ⟨⊥, zero_mem _, inferInstance, fun a w hw => by
      rw [(Submodule.mem_bot k).1 hw, map_zero]; exact zero_mem _, bot_le⟩
    fun v w ⟨N, hv, hN, hNρ, hNW⟩ ⟨M, hw, hM, hMρ, hMW⟩ =>
      ⟨N ⊔ M, Submodule.add_mem_sup hv hw, inferInstance, fun a u hu => by
        obtain ⟨n, hn, m, hm, rfl⟩ := Submodule.mem_sup.1 hu
        rw [map_add]
        exact Submodule.add_mem_sup (hNρ a n hn) (hMρ a m hm),
      sup_le (hNW.trans (iSup_mono fun x => inf_le_inf_right _ le_sup_left))
        (hMW.trans (iSup_mono fun x => inf_le_inf_right _ le_sup_right))⟩
  exact ⟨⟨X, hX⟩, LinearEquiv.refl k _, fun j => ObjectProperty.homMk
    ⟨leg c j, fun a => LinearMap.ext fun v => (hρ a j v).symm, fun x v hv => hW x j v hv⟩,
    fun j v => rfl⟩

end Colimit

section Reflect

variable {J : Type u} [Category.{u} J] {K : J ⥤ LocallyFiniteLusztigRep G k q}

/-- The functor to vector spaces reflects colimits. -/
def isColimitOfUnderlying (s : Cocone K) (hs : IsColimit ((underlying G k q).mapCocone s)) :
    IsColimit s where
  desc t :=
    let φ : s.pt.obj.V →ₗ[k] t.pt.obj.V := (hs.desc ((underlying G k q).mapCocone t)).hom
    have hφ : ∀ j v, φ (leg ((underlying G k q).mapCocone s) j v) = (t.ι.app j).hom.1 v :=
      fun j v => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (hs.fac ((underlying G k q).mapCocone t) j)) v
    have hcomm : ∀ (a : ∀ X : LusztigRep G k q, Module.End k X.V)
        (_ : ∀ {X Y : LusztigRep G k q} (f : X ⟶ Y), f.1 ∘ₗ a X = a Y ∘ₗ f.1),
        φ ∘ₗ a s.pt.obj = a t.pt.obj ∘ₗ φ := fun a ha => linearMap_ext hs fun j v => by
      have h := LinearMap.congr_fun (ha (s.ι.app j).hom) v
      have h' := LinearMap.congr_fun (ha (t.ι.app j).hom) v
      exact (congrArg φ h.symm).trans ((hφ j _).trans (h'.trans (congrArg _ (hφ j v).symm)))
    ObjectProperty.homMk ⟨φ, fun a => hcomm (fun X => X.ρ a) fun f => f.2.1 a, fun x v hv => by
      have h := LinearMap.congr_fun
        (hcomm (fun X => X.proj x) fun {X Y} f => X.comp_proj f.2.2 x) v
      rw [LinearMap.comp_apply, s.pt.obj.proj_of_mem hv] at h
      exact h ▸ t.pt.obj.proj_mem x (φ v)⟩
  fac t j := ObjectProperty.hom_ext _ (LusztigRep.hom_ext (ModuleCat.hom_ext_iff.1
    (hs.fac ((underlying G k q).mapCocone t) j)))
  uniq t f hf := ObjectProperty.hom_ext _ (LusztigRep.hom_ext (ModuleCat.hom_ext_iff.1
    (hs.uniq ((underlying G k q).mapCocone t) ((underlying G k q).map f) fun j =>
      congrArg (underlying G k q).map (hf j))))

/-- Every small diagram has a colimit, and its vector space is the colimit of the vector
spaces. -/
theorem exists_isColimit (K : J ⥤ LocallyFiniteLusztigRep G k q) :
    ∃ s : Cocone K, Nonempty (IsColimit s) ∧
      Nonempty (IsColimit ((underlying G k q).mapCocone s)) := by
  have hc := colimit.isColimit (K ⋙ underlying G k q)
  obtain ⟨X, e, f, hf⟩ := exists_colimitObj hc
  let s : Cocone K :=
    { pt := X
      ι := { app := f
             naturality := fun i j g => ObjectProperty.hom_ext _ (LusztigRep.hom_ext
               (LinearMap.ext fun v => by
                 refine (hf j _).trans (Eq.trans ?_ (hf i v).symm)
                 rw [leg_map])) } }
  have hs : IsColimit ((underlying G k q).mapCocone s) := hc.ofIsoColimit
    (Cocone.ext e.toModuleIso fun j => ModuleCat.hom_ext (LinearMap.ext fun v => (hf j v).symm))
  exact ⟨s, ⟨isColimitOfUnderlying s hs⟩, ⟨hs⟩⟩

end Reflect

variable (G k q) in
/-- The category of locally finite-dimensional objects of `Rep_q(G)` has small colimits. -/
theorem hasColimits : HasColimitsOfSize.{u, u} (LocallyFiniteLusztigRep G k q) :=
  ⟨fun _ _ => ⟨fun K => by
    obtain ⟨s, ⟨hs⟩, -⟩ := exists_isColimit K
    exact ⟨⟨s, hs⟩⟩⟩⟩

variable (G k q) in
/-- Colimits of locally finite-dimensional objects of `Rep_q(G)` are computed on the underlying
vector spaces. -/
theorem preservesColimits_underlying : PreservesColimitsOfSize.{u, u} (underlying G k q) :=
  ⟨fun {_ _} => ⟨fun {K} => by
    obtain ⟨s, ⟨hs⟩, ⟨hs'⟩⟩ := exists_isColimit K
    exact preservesColimit_of_preserves_colimit_cocone hs hs'⟩⟩

end FurtherNotions.ModuliAlgebra

end
