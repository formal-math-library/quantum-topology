import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.StalkBasis
import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.Sections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.EtaleCovers

/-!
# Sections of the cohomology of complexes of sheaves

A cycle of a complex of sheaves on the charts of a quotient stack is a section of the cohomology. It
vanishes near a point if and only if it is a boundary there, and every section is one of a cycle
near each point.

## Main definitions

* `FurtherNotions.WebsterWilliamson.cycleClass E p`: the sections of the cohomology that cycles give.
* `FurtherNotions.WebsterWilliamson.IsBoundaryAt E z T`: the boundaries near a point.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_cycleClass_eq`
* `FurtherNotions.WebsterWilliamson.vanishesAt_cycleClass_iff`
* `FurtherNotions.WebsterWilliamson.isStalkBasis_of_cycles`: cycles that give a basis of the stalks.
-/

open CategoryTheory Limits Opposite WebsterWilliamson QuotientStack StatementNotions.EtaleCohomology
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (E : ShortComplex (Charts.WeilSheaf S F R))

/-- Near every point of a chart, a section lifts along an epimorphism of sheaves. -/
theorem exists_isEtale_app_eq {G H : Charts.WeilSheaf S F R} (g : G ⟶ H) [Epi g] {p : Chart S F}
    (s : H.obj.obj (op p)) (T : PrimeSpectrum p.ring) : ∃ (q : Chart S F) (f : q ⟶ p),
      Chart.IsEtale f ∧ T ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        ∃ t, g.hom.app _ t = H.obj.map f.op s := by
  obtain ⟨ι, -, q, f, hf, hT, h⟩ := exists_etale_app_eq g s
  obtain ⟨i, hi⟩ := hT T
  exact ⟨q i, f i, hf i, hi, h i⟩

/-- The cycles of a complex of sheaves on a chart. -/
def cycleEquiv (p : Chart S F) :
    E.cycles.obj.obj (op p) ≃ₗ[R] LinearMap.ker (E.g.hom.app (op p)).hom :=
  .ofBijective ((E.iCycles.hom.app (op p)).hom.codRestrict _ fun c ↦
    ConcreteCategory.congr_hom (congr(($(E.iCycles_g)).hom.app (op p))) c) <| by
      refine ⟨fun c c' h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
      · refine sectionEquiv.symm.injective ((cancel_mono E.iCycles).1 (sectionEquiv.injective ?_))
        rw [sectionEquiv_comp, sectionEquiv_comp, AddEquiv.apply_symm_apply,
          AddEquiv.apply_symm_apply]
        exact congrArg Subtype.val h
      · have h : sectionEquiv.symm z ≫ E.g = 0 := sectionEquiv.injective <| by
          rw [sectionEquiv_comp, AddEquiv.apply_symm_apply, map_zero]
          exact hz
        refine ⟨sectionEquiv (E.liftCycles _ h), Subtype.ext ?_⟩
        refine (sectionEquiv_comp _ _).symm.trans ?_
        rw [E.liftCycles_i, AddEquiv.apply_symm_apply]

/-- The section of the cohomology that a cycle gives. -/
def cycleClass (p : Chart S F) :
    LinearMap.ker (E.g.hom.app (op p)).hom →ₗ[R] E.homology.obj.obj (op p) :=
  (E.homologyπ.hom.app (op p)).hom ∘ₗ (cycleEquiv E p).symm.toLinearMap

variable {E} {p q : Chart S F}

theorem map_mem_ker (f : p ⟶ q) {z : E.X₂.obj.obj (op q)}
    (hz : z ∈ LinearMap.ker (E.g.hom.app (op q)).hom) :
    E.X₂.obj.map f.op z ∈ LinearMap.ker (E.g.hom.app (op p)).hom :=
  (NatTrans.naturality_apply E.g.hom f.op z).trans ((congrArg _ hz).trans (map_zero _))

theorem map_cycleEquiv_symm (f : p ⟶ q) (z : LinearMap.ker (E.g.hom.app (op q)).hom) :
    E.cycles.obj.map f.op ((cycleEquiv E q).symm z) =
      (cycleEquiv E p).symm ⟨E.X₂.obj.map f.op z, map_mem_ker f z.2⟩ := by
  rw [LinearEquiv.eq_symm_apply]
  refine Subtype.ext ((NatTrans.naturality_apply E.iCycles.hom f.op _).trans (congrArg _ ?_))
  exact congrArg Subtype.val ((cycleEquiv E q).apply_symm_apply z)

theorem map_cycleClass (f : p ⟶ q) (z : LinearMap.ker (E.g.hom.app (op q)).hom) :
    E.homology.obj.map f.op (cycleClass E q z) =
      cycleClass E p ⟨E.X₂.obj.map f.op z, map_mem_ker f z.2⟩ :=
  (NatTrans.naturality_apply E.homologyπ.hom f.op _).symm.trans
    (congrArg (E.homologyπ.hom.app (op p)) (map_cycleEquiv_symm f z))

/-- Near every point, a section of the cohomology comes from a cycle. -/
theorem exists_cycleClass_eq (t : E.homology.obj.obj (op p)) (T : PrimeSpectrum p.ring) :
    ∃ (q : Chart S F) (f : q ⟶ p), Chart.IsEtale f ∧
      T ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        ∃ z, cycleClass E q z = E.homology.obj.map f.op t := by
  obtain ⟨q, f, hf, hT, c, hc⟩ := exists_isEtale_app_eq E.homologyπ t T
  exact ⟨q, f, hf, hT, cycleEquiv E q c,
    (congrArg (E.homologyπ.hom.app (op q)) ((cycleEquiv E q).symm_apply_apply c)).trans hc⟩

variable (E) in
/-- A section is a boundary near a point. -/
def IsBoundaryAt (z : E.X₂.obj.obj (op p)) (T : PrimeSpectrum p.ring) : Prop :=
  ∃ (q : Chart S F) (f : q ⟶ p), Chart.IsEtale f ∧
    T ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
      ∃ y, E.f.hom.app (op q) y = E.X₂.obj.map f.op z

/-- The section of a cycle vanishes where the cycle is a boundary. -/
theorem vanishesAt_cycleClass_iff (z : LinearMap.ker (E.g.hom.app (op p)).hom)
    (T : PrimeSpectrum p.ring) :
    VanishesAt E.homology (cycleClass E p z) T ↔ IsBoundaryAt E z.1 T := by
  constructor
  · rintro ⟨q, f, hf, ⟨Q, rfl⟩, h⟩
    let c := (cycleEquiv E q).symm ⟨E.X₂.obj.map f.op z, map_mem_ker f z.2⟩
    have hc : sectionEquiv.symm c ≫ E.homologyπ = 0 := sectionEquiv.injective <| by
      rw [sectionEquiv_comp, AddEquiv.apply_symm_apply, map_zero]
      exact (map_cycleClass f z).symm.trans h
    have : Epi (kernel.lift E.homologyπ E.toCycles E.toCycles_comp_homologyπ) :=
      (ShortComplex.exact_of_g_is_cokernel (.mk _ _ E.toCycles_comp_homologyπ)
        E.homologyIsCokernel).epi_kernelLift
    obtain ⟨r, g, hg, ⟨Q', rfl⟩, y, hy⟩ := exists_isEtale_app_eq
      (kernel.lift E.homologyπ E.toCycles E.toCycles_comp_homologyπ)
        (sectionEquiv (kernel.lift _ _ hc)) Q
    refine ⟨r, g ≫ f, hg.comp hf, ⟨Q', rfl⟩, y, ?_⟩
    have h₁ : kernel.lift E.homologyπ E.toCycles E.toCycles_comp_homologyπ ≫
        kernel.ι E.homologyπ ≫ E.iCycles = E.f := by rw [kernel.lift_ι_assoc, E.toCycles_i]
    have h₂ : (kernel.ι E.homologyπ ≫ E.iCycles).hom.app (op q)
        (sectionEquiv (kernel.lift _ _ hc)) = E.X₂.obj.map f.op z := by
      rw [← sectionEquiv_comp, kernel.lift_ι_assoc, sectionEquiv_comp, AddEquiv.apply_symm_apply]
      exact congrArg Subtype.val ((cycleEquiv E q).apply_symm_apply _)
    calc
      _ = (kernel.ι E.homologyπ ≫ E.iCycles).hom.app (op r) _ :=
        (ConcreteCategory.congr_hom (congr(($h₁).hom.app (op r))) y).symm
      _ = _ := (congrArg _ hy).trans (NatTrans.naturality_apply _ g.op _)
      _ = _ := congrArg _ h₂
      _ = _ := (ConcreteCategory.congr_hom (E.X₂.obj.map_comp f.op g.op) z.1).symm
  · rintro ⟨q, f, hf, hT, y, hy⟩
    refine ⟨q, f, hf, hT, (map_cycleClass f z).trans ?_⟩
    have h : (cycleEquiv E q).symm ⟨E.X₂.obj.map f.op z, map_mem_ker f z.2⟩ =
        E.toCycles.hom.app (op q) y := by
      rw [LinearEquiv.symm_apply_eq]
      refine Subtype.ext (hy.symm.trans ?_)
      exact ConcreteCategory.congr_hom (congr(($(E.toCycles_i)).hom.app (op q))).symm y
    exact (congrArg (E.homologyπ.hom.app (op q)) h).trans
      (ConcreteCategory.congr_hom (congr(($(E.toCycles_comp_homologyπ)).hom.app (op q))) y)

/-- A section that vanishes near a point vanishes near the points that specialise to it. -/
theorem vanishesAt_of_specializes {G : Charts.WeilSheaf S F R} {t : G.obj.obj (op p)}
    {T T' : PrimeSpectrum p.ring} (h : VanishesAt G t T') (hT : T ⤳ T') : VanishesAt G t T := by
  obtain ⟨q, f, hf, hT', h⟩ := h
  exact ⟨q, f, hf, hT.mem_open (Chart.IsEtale.isOpenMap_comap hf).isOpen_range hT', h⟩

/-- It is enough to consider the closed points. -/
theorem isStalkBasis_of_isClosed {ℓ : ℕ} {G : Charts.WeilSheaf S F R} {ι : Type*} {u : ι → Rˣ}
    {s : ι → ∀ p : Chart S F, G.obj.obj (op p)}
    {N : ∀ {p : Chart S F}, PrimeSpectrum p.ring → Finset ι}
    (h₁ : ∀ {p q : Chart S F} (f : p ⟶ q) (i : ι),
      G.obj.map f.op (s i q) = ((u i ^ f.power : Rˣ) : R) • s i p)
    (h₂ : ∀ {p q : Chart S F} (f : p ⟶ q) (T : PrimeSpectrum p.ring),
      N (T.comap f.algHom.toRingHom) = N T)
    (h₃ : ∀ {p : Chart S F} {Z : Set (PrimeSpectrum p.ring)}, IsClosed Z → IsIrreducible Z →
      ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ ∀ P ∈ Z ∩ U, ∀ Q ∈ Z ∩ U, N P = N Q)
    (h₄ : ∀ {p : Chart S F} (t : G.obj.obj (op p)) (T : PrimeSpectrum p.ring), IsClosed {T} →
      ∃ a : ι → R, VanishesAt G (t - ∑ i ∈ N T, a i • s i p) T)
    (h₅ : ∀ {p : Chart S F} (a : ι → R) (T : PrimeSpectrum p.ring), IsClosed {T} →
      (VanishesAt G (∑ i ∈ N T, a i • s i p) T ↔ ∀ i ∈ N T, (ℓ : R) ^ p.level ∣ a i)) :
    IsStalkBasis ℓ G u s N := by
  have key {p : Chart S F} (T : PrimeSpectrum p.ring) {V : Set (PrimeSpectrum p.ring)}
      (hV : IsOpen V) (hT : T ∈ V) : ∃ T' ∈ V, IsClosed {T'} ∧ T ⤳ T' ∧ N T' = N T := by
    have := isJacobsonRing_of_finiteType (A := F) (B := p.ring)
    obtain ⟨U, hU, ⟨P, hP, hPU⟩, h⟩ :=
      h₃ isClosed_closure (isIrreducible_singleton (x := T)).closure
    have hTU : T ∈ U := (specializes_iff_mem_closure.2 hP).mem_open hU hPU
    obtain ⟨T', ⟨hT', hTU', hTV⟩, hc⟩ := nonempty_inter_closedPoints
      (Z := closure {T} ∩ (U ∩ V)) ⟨T, subset_closure rfl, hTU, hT⟩
      (isClosed_closure.isLocallyClosed.inter (hU.inter hV).isLocallyClosed)
    exact ⟨T', hTV, hc, specializes_iff_mem_closure.2 hT', h _ ⟨hT', hTU'⟩ _
      ⟨subset_closure rfl, hTU⟩⟩
  refine ⟨h₁, h₂, h₃, fun t T ↦ ?_, fun a T ↦ ⟨fun ⟨q, f, hf, hT, h⟩ ↦ ?_, fun h ↦ ?_⟩⟩
  · obtain ⟨T', -, hT', h, hN⟩ := key T isOpen_univ trivial
    obtain ⟨a, ha⟩ := h₄ t T' hT'
    exact ⟨a, hN ▸ vanishesAt_of_specializes ha h⟩
  · obtain ⟨T', hV, hT', -, hN⟩ := key T (Chart.IsEtale.isOpenMap_comap hf).isOpen_range hT
    exact hN ▸ (h₅ a T' hT').1 ⟨q, f, hf, hV, hN ▸ h⟩
  · obtain ⟨T', -, hT', h', hN⟩ := key T isOpen_univ trivial
    exact hN ▸ vanishesAt_of_specializes ((h₅ a T' hT').2 (hN ▸ h)) h'

/-- Isomorphisms of sheaves preserve bases of the stalks. -/
theorem IsStalkBasis.of_iso {ℓ : ℕ} {G G' : Charts.WeilSheaf S F R} {ι : Type*} {u : ι → Rˣ}
    {s : ι → ∀ p : Chart S F, G.obj.obj (op p)}
    {N : ∀ {p : Chart S F}, PrimeSpectrum p.ring → Finset ι} (h : IsStalkBasis ℓ G u s N)
    (e : G ≅ G') : IsStalkBasis ℓ G' u (fun i p ↦ e.hom.hom.app (op p) (s i p)) N := by
  have h₁ {p : Chart S F} (t : G.obj.obj (op p)) (T : PrimeSpectrum p.ring)
      (ht : VanishesAt G t T) : VanishesAt G' (e.hom.hom.app (op p) t) T := by
    obtain ⟨q, f, hf, hT, h⟩ := ht
    exact ⟨q, f, hf, hT, (NatTrans.naturality_apply e.hom.hom f.op t).symm.trans
      ((congrArg _ h).trans (map_zero _))⟩
  have h₂ {p : Chart S F} (t : G'.obj.obj (op p)) (T : PrimeSpectrum p.ring)
      (ht : VanishesAt G' t T) : VanishesAt G (e.inv.hom.app (op p) t) T := by
    obtain ⟨q, f, hf, hT, h⟩ := ht
    exact ⟨q, f, hf, hT, (NatTrans.naturality_apply e.inv.hom f.op t).symm.trans
      ((congrArg _ h).trans (map_zero _))⟩
  have h₃ {p : Chart S F} (t : G.obj.obj (op p)) :
      e.inv.hom.app (op p) (e.hom.hom.app (op p) t) = t :=
    ConcreteCategory.congr_hom (congr(($(e.hom_inv_id)).hom.app (op p))) t
  have h₄ {p : Chart S F} (t : G'.obj.obj (op p)) :
      e.hom.hom.app (op p) (e.inv.hom.app (op p) t) = t :=
    ConcreteCategory.congr_hom (congr(($(e.inv_hom_id)).hom.app (op p))) t
  have h₅ {p : Chart S F} (a : ι → R) (J : Finset ι) :
      e.hom.hom.app (op p) (∑ i ∈ J, a i • s i p) =
        ∑ i ∈ J, a i • e.hom.hom.app (op p) (s i p) := by
    rw [_root_.map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  refine ⟨fun f i ↦ ?_, h.comap_eq, h.exists_isOpen, fun {p} t T ↦ ?_, fun {p} a T ↦ ?_⟩
  · exact (NatTrans.naturality_apply e.hom.hom f.op _).symm.trans
      ((congrArg _ (h.map_eq f i)).trans (map_smul _ _ _))
  · obtain ⟨a, ha⟩ := h.exists_vanishesAt (e.inv.hom.app (op p) t) T
    exact ⟨a, by simpa only [map_sub, h₄, h₅] using h₁ _ _ ha⟩
  · rw [← h.vanishesAt_iff a T, ← h₅]
    exact ⟨fun h ↦ by simpa only [h₃] using h₂ _ _ h, h₁ _ _⟩

/-- Cycles give a basis of the stalks of the cohomology, if they are a basis of the cycles modulo
boundaries near each closed point. -/
theorem isStalkBasis_of_cycles {ℓ : ℕ} {ι : Type*} {u : ι → Rˣ}
    {c : ι → ∀ p : Chart S F, LinearMap.ker (E.g.hom.app (op p)).hom}
    {N : ∀ {p : Chart S F}, PrimeSpectrum p.ring → Finset ι}
    (hℓ : ∀ (p : Chart S F) (x : E.X₂.obj.obj (op p)), (ℓ : R) ^ p.level • x = 0)
    (h₁ : ∀ {p q : Chart S F} (f : p ⟶ q) (i : ι) (T : PrimeSpectrum p.ring), IsBoundaryAt E
      (E.X₂.obj.map f.op (c i q).1 - ((u i ^ f.power : Rˣ) : R) • (c i p).1) T)
    (h₂ : ∀ {p q : Chart S F} (f : p ⟶ q) (T : PrimeSpectrum p.ring),
      N (T.comap f.algHom.toRingHom) = N T)
    (h₃ : ∀ {p : Chart S F} {Z : Set (PrimeSpectrum p.ring)}, IsClosed Z → IsIrreducible Z →
      ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ ∀ P ∈ Z ∩ U, ∀ Q ∈ Z ∩ U, N P = N Q)
    (h₄ : ∀ {p : Chart S F} (z : LinearMap.ker (E.g.hom.app (op p)).hom) (T : PrimeSpectrum p.ring),
      IsClosed {T} → ∃ a : ι → R, IsBoundaryAt E (z - ∑ i ∈ N T, a i • c i p).1 T)
    (h₅ : ∀ {p : Chart S F} (a : ι → R) (T : PrimeSpectrum p.ring), IsClosed {T} →
      IsBoundaryAt E (∑ i ∈ N T, a i • c i p).1 T → ∀ i ∈ N T, (ℓ : R) ^ p.level ∣ a i) :
    IsStalkBasis ℓ E.homology u (fun i p ↦ cycleClass E p (c i p)) N := by
  have h₆ {p q : Chart S F} (f : p ⟶ q) (i : ι) : E.homology.obj.map f.op (cycleClass E q (c i q)) =
      ((u i ^ f.power : Rˣ) : R) • cycleClass E p (c i p) := by
    rw [map_cycleClass, ← sub_eq_zero, ← map_smul, ← map_sub]
    exact eq_zero_of_vanishesAt fun T ↦ (vanishesAt_cycleClass_iff _ T).2 (h₁ f i T)
  refine isStalkBasis_of_isClosed h₆ h₂ h₃ (fun {p} t T hT ↦ ?_) fun {p} a T hT ↦ ⟨fun h ↦ ?_,
    fun h ↦ ?_⟩
  · obtain ⟨q, f, hf, ⟨Q, hQ⟩, z, hz⟩ := exists_cycleClass_eq t T
    have := isJacobsonRing_of_finiteType (A := F) (B := q.ring)
    obtain ⟨Q', hQ', hc⟩ := nonempty_inter_closedPoints ⟨Q, hQ⟩
      (hT.preimage (PrimeSpectrum.continuous_comap f.algHom.toRingHom)).isLocallyClosed
    obtain rfl : PrimeSpectrum.comap f.algHom.toRingHom Q' = T := hQ'
    obtain ⟨a, ha⟩ := h₄ z Q' hc
    obtain ⟨r, g, hg, ⟨P, hP⟩, h⟩ := (vanishesAt_cycleClass_iff _ Q').2 ha
    refine ⟨a, r, g ≫ f, hg.comp hf, ⟨P, congrArg (PrimeSpectrum.comap f.algHom.toRingHom) hP⟩, ?_⟩
    have h₇ : E.homology.obj.map f.op (t - ∑ i ∈ N (Q'.comap f.algHom.toRingHom),
        a i • cycleClass E p (c i p)) = cycleClass E q (z - ∑ i ∈ N Q', a i • c i q) := by
      rw [map_sub, map_sub, hz, map_sum, map_sum, h₂]
      refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [map_smul, map_smul, h₆, hf.power_eq, zpow_zero, Units.val_one, one_smul]
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, h₇, h]
  · refine h₅ a T hT ((vanishesAt_cycleClass_iff _ T).1 ?_)
    rw [map_sum]
    simpa only [map_smul] using h
  · refine ⟨p, 𝟙 p, .id, ⟨T, rfl⟩, (congrArg _ (Finset.sum_eq_zero fun i hi ↦ ?_)).trans
      (map_zero _)⟩
    obtain ⟨b, hb⟩ := h i hi
    have h₀ : (ℓ : R) ^ p.level • c i p = 0 := Subtype.ext (hℓ p _)
    rw [hb, mul_comm, mul_smul, ← map_smul, h₀, map_zero, smul_zero]

end FurtherNotions.WebsterWilliamson
