/-
One-relator quotients over trees are locally indicable.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.Spelling
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# One-relator quotients over trees are locally indicable

Let a group act on a tree, freely on the edges, with locally indicable stabilisers of the vertices,
and let `w` be primitive on its axis.  Then the quotient by the normal closure of `w` is locally
indicable: this is the theorem of Howie on one-relator products without proper powers.

A finitely generated subgroup of the quotient without rational characters lifts to a group whose
characters are detected by finitely many conjugates of `w`.  Their loops can be removed down to a
tree, so this group dies in the quotient.

## Main results

* `TreeSpelling.Axis.isLocallyIndicable_quotient`.

This file contains lemmas and auxiliary definitions only.
-/

namespace TreeSpelling

open NormalSurfaces.Haken Finset
open scoped Classical

variable {G E V : Type*} [Group G] [MulAction G E] [MulAction G V] {T : FreeTree G E V} {w : G}

namespace Family

variable {A : Axis T w} {H : Subgroup G} {ι : Type*} (F : Family A H ι) [NeZero A.period]

theorem loopSystem_ends {e : E} (he : cls H e ∈ F.core.edges) (b : Bool) :
    F.loopSystem.ends (cls H e) b = ⟨cls H (T.ends e b), F.core.ends_mem_verts he b⟩ := by
  show dite _ _ _ = _
  rw [dif_pos (by rw [FreeTree.endClass_cls]; exact F.core.ends_mem_verts he b)]
  rfl

/-- A potential on the classes gives the values of the walks. -/
theorem eq_mul_classValue {M : Type*} [Group M] {Λ : EdgeClass H E → M}
    {Ed' : Finset (EdgeClass H E)} (hEd : Ed' ⊆ F.core.edges) {φ : ↥F.core.verts → M}
    (hφ : ∀ q ∈ Ed', φ (F.loopSystem.ends q true) = φ (F.loopSystem.ends q false) * Λ q)
    {x y : V} {l : List (E × Bool)} (hl : IsEdgeWalk T.ends x l y)
    (hlE : ∀ s ∈ l, cls H s.1 ∈ Ed') (hx : cls H x ∈ F.core.verts) (hy : cls H y ∈ F.core.verts) :
    φ ⟨cls H y, hy⟩ = φ ⟨cls H x, hx⟩ * classValue Λ l := by
  induction l generalizing x with
  | nil => obtain rfl : x = y := hl; simp
  | cons s l ih =>
    have hs := hlE s List.mem_cons_self
    have hs' := hEd hs
    have h := hφ _ hs
    rw [F.loopSystem_ends hs', F.loopSystem_ends hs'] at h
    rw [ih hl.2 (fun t ht => hlE t (List.mem_cons_of_mem _ ht)) (F.core.ends_mem_verts hs' _),
      classValue_cons Λ s l, ← mul_assoc]
    congr 1
    obtain ⟨e, b⟩ := s
    have hx' : (⟨cls H x, hx⟩ : ↥F.core.verts) =
        ⟨cls H (T.ends e (!b)), F.core.ends_mem_verts hs' _⟩ :=
      Subtype.ext (congrArg (cls H) hl.1.symm)
    rw [hx']
    cases b
    · simp [classValue, EdgeForest.walkValue, eq_mul_inv_iff_mul_eq]
      exact h.symm
    · simpa [classValue, EdgeForest.walkValue] using h

omit [NeZero A.period] in
/-- A section of the action of the group on the vertices over the core. -/
theorem exists_section (hsp : F.core.special = ∅) : ∃ sec : V → ↥H,
    ∀ {x}, cls H x ∈ F.core.verts → ∀ h : ↥H, sec ((h : G) • x) = h * sec x := by
  have hsec : ∀ x : V, ∃ h : ↥H, (h : G) • (cls H x).out = x := fun x => by
    obtain ⟨h, hh, he⟩ := cls_eq_iff.1 (Quotient.out_eq (cls H x)).symm
    exact ⟨⟨h, hh⟩, he⟩
  choose sec hsec using hsec
  refine ⟨sec, fun {x} hx h => ?_⟩
  have h₁ := hsec ((h : G) • x)
  rw [cls_smul h.2] at h₁
  have h₂ : (((h * sec x)⁻¹ * sec ((h : G) • x) : ↥H) : G) • (cls H x).out = (cls H x).out := by
    rw [Subgroup.coe_mul, mul_smul, h₁, Subgroup.coe_inv, inv_smul_eq_iff, Subgroup.coe_mul,
      mul_smul, hsec]
  exact (inv_mul_eq_one.1 (Subtype.ext (F.core.eq_one_of_smul_eq
    (by rw [show cls H (cls H x).out = cls H x from Quotient.out_eq _]; exact hx)
    (by simp [hsp]) ((h * sec x)⁻¹ * sec ((h : G) • x)).2 h₂))).symm

/-- The loops of an admissible subfamily use its edges. -/
theorem edge_mem_of_admissible {R : Finset ι} {Ed' : Finset (EdgeClass H E)}
    (hadm : F.loopSystem.Admissible R Ed') {f : ι} (hf : f ∈ R) (j : ℤ) :
    cls H (F.rep f • (A.dart j).1) ∈ Ed' := by
  have h₁ := Int.emod_nonneg j (b := (A.period : ℤ)) (by have := A.period_pos; omega)
  have h₂ := Int.emod_lt_of_pos j (b := (A.period : ℤ)) (by have := A.period_pos; omega)
  obtain ⟨k, hk⟩ : ∃ k : Fin A.period, (k : ℤ) = j % A.period :=
    ⟨⟨(j % (A.period : ℤ)).toNat, by omega⟩, Int.toNat_of_nonneg h₁⟩
  rw [show j = (k : ℤ) + (j / A.period) * A.period by
    rw [hk, mul_comm]; exact (Int.emod_add_mul_ediv j _).symm, F.cls_edge_periodic]
  exact hadm.mem (f, k) hf

/-- The rest of a loop avoids its private edge. -/
theorem rest_mem_erase [DecidableEq ι] {R : Finset ι} {Ed' : Finset (EdgeClass H E)}
    (hadm : F.loopSystem.Admissible R Ed') {g : ι} {i₀ : Fin A.period} (hg : g ∈ R)
    (hpriv : F.loopSystem.IsPrivate R (g, i₀)) :
    ∀ s ∈ F.loopWalk g ((i₀ : ℤ) + 1) (A.period - 1),
      cls H s.1 ∈ Ed'.erase (cls H (F.rep g • (A.dart i₀).1)) := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  obtain ⟨j, h₁, h₂, rfl⟩ := A.exists_of_mem_segment ht
  obtain ⟨k, hk⟩ : ∃ k : Fin A.period, (k : ℤ) = j % A.period := by
    have h₁ := Int.emod_nonneg j (b := (A.period : ℤ)) (by have := A.period_pos; omega)
    have h₂ := Int.emod_lt_of_pos j (b := (A.period : ℤ)) (by have := A.period_pos; omega)
    exact ⟨⟨(j % (A.period : ℤ)).toNat, by omega⟩, Int.toNat_of_nonneg h₁⟩
  have hj : j = (k : ℤ) + (j / A.period) * A.period := by
    rw [hk, mul_comm]; exact (Int.emod_add_mul_ediv j _).symm
  rw [moveDart_fst, hj, F.cls_edge_periodic]
  refine mem_erase.2 ⟨fun hke => ?_, hadm.mem (g, k) hg⟩
  obtain rfl : k = i₀ := (Prod.ext_iff.1 (hpriv (g, k) hg hke)).2
  have := k.2
  rcases lt_trichotomy (j / (A.period : ℤ)) 0 with hd | hd | hd
  · have : (j / (A.period : ℤ)) * A.period ≤ -(A.period : ℤ) := by nlinarith
    omega
  · rw [hd, zero_mul] at hj
    omega
  · have : (A.period : ℤ) ≤ (j / (A.period : ℤ)) * A.period := by nlinarith
    omega

/-- **Labels that kill the loops are differences of a function of the vertex classes.** -/
theorem exists_classPotential [DecidableEq ι] [Fintype ι] {M : Type*} [Group M]
    (Λ : EdgeClass H E → M) (R : Finset ι) (Ed' : Finset (EdgeClass H E))
    (hadm : F.loopSystem.Admissible R Ed') (hEd : Ed' ⊆ F.core.edges)
    (hkill : ∀ f ∈ R, classValue Λ (F.loopWalk f 0 A.period) = 1) :
    ∃ φ : ↥F.core.verts → M,
      ∀ q ∈ Ed', φ (F.loopSystem.ends q true) = φ (F.loopSystem.ends q false) * Λ q := by
  induction R using Finset.strongInduction generalizing Ed' with
  | _ R ih =>
  rcases R.eq_empty_or_nonempty with rfl | hR
  · obtain ⟨q₀, hq₀⟩ := F.core.nonempty
    induction q₀ using Quotient.inductionOn' with | h e₀ => ?_
    have : Nonempty (EdgeClass H E) := ⟨cls H e₀⟩
    obtain ⟨Fo, hFo⟩ := hadm.exists_forest ⟨_, F.core.ends_mem_verts hq₀ true⟩
    obtain ⟨C, hC⟩ := Fo.exists_potential Λ
    exact ⟨fun z => C (.inl z), fun q hq => by
      show C (.inl _) = C (.inl _) * _
      rw [← hFo q hq, ← hFo q hq]; exact hC q⟩
  · obtain ⟨⟨g, i₀⟩, hg, hpriv⟩ := hadm.exists_private hR
    change g ∈ R at hg
    obtain ⟨φ, hφ⟩ := ih (R.erase g) (erase_ssubset hg) _ (hadm.erase (p := (g, i₀)) hg hpriv)
      ((erase_subset _ _).trans hEd) (fun f hf => hkill f (mem_erase.1 hf).2)
    refine ⟨φ, fun q hq => ?_⟩
    by_cases hqe : q = cls H (F.rep g • (A.dart i₀).1)
    · subst hqe
      set e := F.rep g • (A.dart i₀).1
      have hgmem : cls H e ∈ F.core.edges := hEd hq
      have hrest := F.rest_mem_erase hadm hg hpriv
      have hperiod : (i₀ : ℤ) + 1 + ((A.period - 1 : ℕ) : ℤ) = (i₀ : ℤ) + A.period := by
        have := A.period_pos; omega
      have hw := F.isEdgeWalk_loopWalk g ((i₀ : ℤ) + 1) (A.period - 1)
      rw [hperiod] at hw
      have h₁ := F.eq_mul_classValue (Λ := Λ) ((erase_subset _ _).trans hEd) hφ hw hrest
        (F.vert_mem g _) (F.vert_mem g _)
      have hv : (⟨cls H (F.rep g • A.pos ((i₀ : ℤ) + A.period)), F.vert_mem g _⟩ : ↥F.core.verts) =
          ⟨cls H (F.rep g • A.pos (i₀ : ℤ)), F.vert_mem g _⟩ := by
        refine Subtype.ext ?_
        simpa using F.cls_pos_periodic g (i₀ : ℤ) 1
      rw [hv] at h₁
      have h₂ := hkill g hg
      rw [← pow_one (classValue Λ _), ← F.classValue_pow_iff Λ 1 g (i₀ : ℤ), pow_one,
        F.classValue_loop] at h₂
      set K := classValue Λ (F.loopWalk g ((i₀ : ℤ) + 1) (A.period - 1))
      rw [F.loopSystem_ends hgmem, F.loopSystem_ends hgmem]
      have he : ∀ b, T.ends e b = F.rep g • T.ends (A.dart i₀).1 b := fun b => T.ends_smul _ _ b
      have hhead : T.ends (A.dart i₀).1 (A.dart i₀).2 = A.pos ((i₀ : ℤ) + 1) := A.head_dart _
      cases hd : (A.dart i₀).2
      · rw [hd] at hhead
        simp only [he, hhead, show T.ends (A.dart i₀).1 true = A.pos (i₀ : ℤ) by
          simp [Axis.pos, FreeTree.tail, hd]]
        rw [h₁]
        simp [classValue, EdgeForest.walkValue, hd, inv_mul_eq_one] at h₂
        rw [h₂]
      · rw [hd] at hhead
        simp only [he, hhead, show T.ends (A.dart i₀).1 false = A.pos (i₀ : ℤ) by
          simp [Axis.pos, FreeTree.tail, hd]]
        rw [h₁]
        simp [classValue, EdgeForest.walkValue, hd, mul_eq_one_iff_eq_inv] at h₂
        rw [h₂, mul_assoc, mul_inv_cancel, mul_one]
    · exact hφ q (mem_erase.2 ⟨hqe, hq⟩)

end Family

/-- **One-relator quotients are locally indicable.** -/
theorem Axis.isLocallyIndicable_quotient (A : Axis T w) (hA : A.Primitive)
    (hloc : ∀ v : V, IsLocallyIndicable ↥(MulAction.stabilizer G v)) :
    IsLocallyIndicable (G ⧸ Subgroup.normalClosure ({w} : Set G)) := by
  intro K hKfg hne
  by_contra! hno
  have : NeZero A.period := ⟨A.period_pos.ne'⟩
  set π := QuotientGroup.mk' (Subgroup.normalClosure ({w} : Set G))
  have hzero : ∀ θ : ↥K → ℚ, (∀ a b, θ (a * b) = θ a + θ b) → θ = 0 := fun θ hadd => by
    by_contra hθ
    obtain ⟨ψ, hψ, -⟩ := Axis.exists_intChar hKfg hadd hθ
    exact hψ (hno ψ)
  obtain ⟨S₀, hS₀⟩ := hKfg
  have hlift : ∀ s : ↥S₀, ∃ g, π g = s := fun s => QuotientGroup.mk_surjective s.1
  choose lift hlift using hlift
  -- Finitely many relators detect all characters.
  let ab : FreeGroup ↥S₀ →* Multiplicative (↥S₀ → ℚ) :=
    FreeGroup.lift fun s => Multiplicative.ofAdd (Pi.single s 1)
  let ev : FreeGroup ↥S₀ →* G := FreeGroup.lift lift
  set rel : Set (↥S₀ → ℚ) := (fun z => (ab z).toAdd) '' {z | π (ev z) = 1}
  have hspan : Submodule.span ℚ rel = ⊤ := by
    by_contra hne'
    obtain ⟨ℓ, hℓ, hℓrel⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne')
    have hvan : ∀ z, π (ev z) = 1 → ℓ (ab z).toAdd = 0 := fun z hz =>
      hℓrel (Submodule.subset_span ⟨z, hz, rfl⟩)
    have hpre : ∀ k : ↥K, ∃ z, π (ev z) = k := by
      suffices h : ∀ k ∈ Subgroup.closure (S₀ : Set (G ⧸ Subgroup.normalClosure ({w} : Set G))),
          ∃ z, π (ev z) = k from fun k => h k (hS₀.symm ▸ k.2)
      intro k hk
      induction hk using Subgroup.closure_induction with
      | mem s hs => exact ⟨FreeGroup.of ⟨s, hs⟩, by simp [ev, hlift]⟩
      | one => exact ⟨1, by simp⟩
      | mul a b _ _ iha ihb =>
        obtain ⟨y, hy⟩ := iha; obtain ⟨z, hz⟩ := ihb
        exact ⟨y * z, by rw [map_mul, map_mul, hy, hz]⟩
      | inv a _ iha =>
        obtain ⟨y, hy⟩ := iha
        exact ⟨y⁻¹, by rw [map_inv, map_inv, hy]⟩
    choose pre hpre using hpre
    let θ : ↥K → ℚ := fun k => ℓ (ab (pre k)).toAdd
    have hθ : ∀ (k : ↥K) (z), π (ev z) = k → θ k = ℓ (ab z).toAdd := fun k z hz => by
      have := hvan (pre k * z⁻¹) (by simp [hz, hpre])
      rw [map_mul, map_inv, toAdd_mul, toAdd_inv, map_add, map_neg] at this
      simp only [θ]
      linarith
    have hadd : ∀ a b, θ (a * b) = θ a + θ b := fun a b => by
      rw [hθ (a * b) (pre a * pre b) (by simp [hpre])]
      simp [θ]
    refine hℓ ((Pi.basisFun ℚ ↥S₀).ext fun s => ?_)
    have hs : (s : G ⧸ Subgroup.normalClosure ({w} : Set G)) ∈ K :=
      hS₀ ▸ Subgroup.subset_closure s.2
    have h := hθ ⟨s, hs⟩ (FreeGroup.of s) (by simp [ev, hlift])
    rw [hzero θ hadd] at h
    simpa [ab] using h.symm
  obtain ⟨b, hb, hbspan, hbli⟩ := exists_linearIndependent ℚ rel
  rw [hspan] at hbspan
  have hbfin : b.Finite := hbli.setFinite
  have hrelS : ∀ x : ↥hbfin.toFinset, ∃ (z : FreeGroup ↥S₀) (S : Finset G), (ab z).toAdd = x ∧
      ev z ∈ Subgroup.closure ((fun c => c * w * c⁻¹) '' (S : Set G)) := fun ⟨x, hx⟩ => by
    obtain ⟨z, hz, hzx⟩ := hb (hbfin.mem_toFinset.1 hx)
    obtain ⟨S, -, hS⟩ :=
      exists_finset_of_mem_normalClosure ((QuotientGroup.eq_one_iff _).1 (show π (ev z) = 1 from hz))
    exact ⟨z, S, hzx, hS⟩
  choose zr Sr hzr hSr using hrelS
  let S : Finset G := insert 1 ((univ : Finset ↥hbfin.toFinset).biUnion Sr)
  let gens : Finset G := (univ : Finset ↥S₀).image lift ∪ S.image fun c => c * w * c⁻¹
  set H : Subgroup G := Subgroup.closure (gens : Set G)
  have hfg : H.FG := ⟨gens, rfl⟩
  have hgen : ∀ c ∈ S, c * w * c⁻¹ ∈ H := fun c hc =>
    Subgroup.subset_closure (mem_union_right _ (mem_image_of_mem _ hc))
  have hliftH : ∀ s, lift s ∈ H := fun s =>
    Subgroup.subset_closure (mem_union_left _ (mem_image_of_mem _ (mem_univ s)))
  have hchar : ∀ θ : ↥H → ℚ, (∀ a b, θ (a * b) = θ a + θ b) →
      (∀ c (hc : c ∈ S), θ ⟨_, hgen c hc⟩ = 0) → θ = 0 := by
    intro θ hadd hθ
    let Θ : ↥H →* Multiplicative ℚ :=
      MonoidHom.mk' (fun h => Multiplicative.ofAdd (θ h)) fun a b => by rw [hadd, ofAdd_add]
    let evH : FreeGroup ↥S₀ →* ↥H := FreeGroup.lift fun s => ⟨lift s, hliftH s⟩
    have hevH : ∀ z, (evH z : G) = ev z := fun z =>
      DFunLike.congr_fun (FreeGroup.ext_hom (f := H.subtype.comp evH) (g := ev)
        fun s => by simp [evH, ev]) z
    let ℓ : (↥S₀ → ℚ) →ₗ[ℚ] ℚ := ∑ s, θ ⟨lift s, hliftH s⟩ • LinearMap.proj s
    have hℓ : ∀ z, ℓ (ab z).toAdd = θ (evH z) := fun z => by
      have h := FreeGroup.ext_hom (f := (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom).comp ab)
        (g := Θ.comp evH) fun s => by simp [ab, ℓ, Θ, evH, Pi.single_apply]
      exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h z)
    have hkerc : ∀ g ∈ Subgroup.closure ((fun c => c * w * c⁻¹) '' (S : Set G)),
        ∀ hg : g ∈ H, θ ⟨g, hg⟩ = 0 := by
      intro g hg hgH
      have hle : Subgroup.closure ((fun c => c * w * c⁻¹) '' (S : Set G)) ≤ Θ.ker.map H.subtype := by
        rw [Subgroup.closure_le]
        rintro _ ⟨c, hc, rfl⟩
        exact ⟨⟨_, hgen c hc⟩, congrArg Multiplicative.ofAdd (hθ c hc), rfl⟩
      obtain ⟨k, hk, rfl⟩ := hle hg
      exact congrArg Multiplicative.toAdd hk
    have hℓ0 : ℓ = 0 := LinearMap.ext_on hbspan fun x hx => by
      let x' : ↥hbfin.toFinset := ⟨x, hbfin.mem_toFinset.2 hx⟩
      rw [show x = (ab (zr x')).toAdd from (hzr x').symm, hℓ, LinearMap.zero_apply]
      refine hkerc _ ?_ (evH (zr x')).2
      rw [hevH]
      exact Subgroup.closure_mono (Set.image_mono (by
        intro c hc
        exact mem_insert_of_mem (mem_biUnion.2 ⟨x', mem_univ _, hc⟩))) (hSr x')
    have hθlift : ∀ s, θ ⟨lift s, hliftH s⟩ = 0 := fun s => by
      have h := hℓ (FreeGroup.of s)
      rw [hℓ0, LinearMap.zero_apply] at h
      simpa [evH] using h.symm
    funext ⟨h, hh⟩
    have hle : H ≤ Θ.ker.map H.subtype := by
      rw [Subgroup.closure_le]
      intro x hx
      rcases mem_union.1 hx with hx | hx
      · obtain ⟨s, -, rfl⟩ := mem_image.1 hx
        exact ⟨⟨_, hliftH s⟩, congrArg Multiplicative.ofAdd (hθlift s), rfl⟩
      · obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
        exact ⟨⟨_, hgen c hc⟩, congrArg Multiplicative.ofAdd (hθ c hc), rfl⟩
    obtain ⟨k, hk, rfl⟩ := hle hh
    exact congrArg Multiplicative.toAdd hk
  obtain ⟨R, F, -, -, hs⟩ :=
    exists_family_of_characters A hA hloc (S := S) ⟨1, mem_insert_self _ _⟩ ∅ hfg hgen hchar
  have hsp := F.special_eq_empty hfg hloc hs
  -- Labels from a section of the action of `H`.
  obtain ⟨secH, hsecH⟩ := F.exists_section hsp
  let sec : V → G := fun x => secH x
  have hsec_smul : ∀ {x}, cls H x ∈ F.core.verts → ∀ {h}, h ∈ H → sec (h • x) = h * sec x :=
    fun {x} hx {h} hh => congrArg Subtype.val (hsecH hx ⟨h, hh⟩)
  let Λ : EdgeClass H E → G ⧸ Subgroup.normalClosure ({w} : Set G) := fun q =>
    (π (sec (T.ends q.out false)))⁻¹ * π (sec (T.ends q.out true))
  have hΛ : ∀ {e : E}, cls H e ∈ F.core.edges →
      Λ (cls H e) = (π (sec (T.ends e false)))⁻¹ * π (sec (T.ends e true)) := by
    intro e he
    obtain ⟨h, hh, hhe⟩ := cls_eq_iff.1 (Quotient.out_eq (cls H e))
    show (π (sec (T.ends (cls H e).out false)))⁻¹ * π (sec (T.ends (cls H e).out true)) = _
    rw [← hhe, T.ends_smul, T.ends_smul, hsec_smul (F.core.ends_mem_verts he _) hh,
      hsec_smul (F.core.ends_mem_verts he _) hh, map_mul, map_mul]
    group
  have hval : ∀ (x y : V) (l : List (E × Bool)), IsEdgeWalk T.ends x l y →
      (∀ s ∈ l, cls H s.1 ∈ F.core.edges) → classValue Λ l = (π (sec x))⁻¹ * π (sec y) := by
    intro x y l
    induction l generalizing x with
    | nil => intro hl _; obtain rfl : x = y := hl; simp
    | cons s l ih =>
      intro hl hlE
      rw [classValue_cons, ih _ hl.2 fun t ht => hlE t (List.mem_cons_of_mem _ ht), ← hl.1]
      obtain ⟨e, c⟩ := s
      cases c <;>
        simp [classValue, EdgeForest.walkValue, hΛ (hlE _ List.mem_cons_self), mul_assoc]
  have hN : ∀ c, π (c * w * c⁻¹) = 1 := fun c => (QuotientGroup.eq_one_iff _).2
    ((Subgroup.normalClosure_normal (s := ({w} : Set G))).conj_mem _
      (Subgroup.subset_normalClosure (Set.mem_singleton w)) c)
  have hkill : ∀ f ∈ (univ : Finset ↥R), classValue Λ (F.loopWalk f 0 A.period) = 1 := by
    intro f _
    rw [hval _ _ _ (F.isEdgeWalk_loopWalk f 0 A.period) fun s hs => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      obtain ⟨j, -, -, rfl⟩ := A.exists_of_mem_segment ht
      exact F.edge_mem f j]
    rw [show F.rep f • A.pos (0 + (A.period : ℤ)) =
        (F.rep f * w * (F.rep f)⁻¹) • F.rep f • A.pos 0 by
      rw [← A.translates_self.smul_pos, mul_smul, mul_smul, inv_smul_smul],
      hsec_smul (F.pos_mem f) (F.conj_mem f), map_mul, hN, one_mul, inv_mul_cancel]
  obtain ⟨φ, hφ⟩ := F.exists_classPotential Λ univ F.core.edges (F.admissible hfg hloc hs)
    subset_rfl hkill
  obtain ⟨e₀, he₀⟩ := F.core.nonempty
  induction e₀ using Quotient.inductionOn' with | h e₀ => ?_
  set v := T.ends e₀ true
  have hv : cls H v ∈ F.core.verts := F.core.ends_mem_verts he₀ true
  have hdie : ∀ h ∈ H, π h = 1 := by
    intro h hh
    have hhv : cls H (h • v) ∈ F.core.verts := by rw [cls_smul hh]; exact hv
    have hpE : ∀ s ∈ T.path v (h • v), cls H s.1 ∈ F.core.edges := fun s hs =>
      F.core.convex _ _ hv hhv _ (List.mem_map_of_mem hs)
    have h₁ := F.eq_mul_classValue subset_rfl hφ (T.path_walk v (h • v)) hpE hv hhv
    rw [show (⟨cls H (h • v), hhv⟩ : ↥F.core.verts) = ⟨cls H v, hv⟩ from
      Subtype.ext (cls_smul hh v), eq_comm, mul_eq_left, hval _ _ _ (T.path_walk v (h • v)) hpE,
      hsec_smul hv hh, map_mul, inv_mul_eq_one, eq_comm, mul_eq_right] at h₁
    exact h₁
  refine hne (eq_bot_iff.2 ?_)
  rw [← hS₀, Subgroup.closure_le]
  intro s hs
  show s ∈ (⊥ : Subgroup (G ⧸ Subgroup.normalClosure ({w} : Set G)))
  rw [Subgroup.mem_bot, ← show π (lift ⟨s, hs⟩) = s from hlift ⟨s, hs⟩, hdie _ (hliftH _)]

end TreeSpelling
