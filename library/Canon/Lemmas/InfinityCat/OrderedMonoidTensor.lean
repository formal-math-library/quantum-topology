import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.OrderedMonoidNerve

/-!
# Families of products of a pair in an ordered monoid

For a subcomplex of the mapping space from two points to one all of whose vertices are active
ordered maps, lifts of the evaluation to the families in an ordered monoid: their existence below
an upper bound of the two products, and their values when they are coCartesian.
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace CommutingObjectsSanity

open OrderedMap MonoidFam

variable {M : Type} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-- The edge of a vertex of the mapping space from two points to one. -/
noncomputable abbrev spaceEdge (k : ((nerve OrderedMap).homSpace two one) _⦋0⦌) :
    (nerve OrderedMap) _⦋1⦌ :=
  SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ homSpaceCylinder (𝟙 _))

/-- A pair has a map over the evaluation of operations, constant at the ends, as soon as `z` is
above both ordered products, and it is coCartesian when `z` is equal to both. -/
theorem exists_family_of_active (S : ((nerve OrderedMap).homSpace two one).Subcomplex)
    (hS : ∀ η : (S : SSet.{0}) _⦋0⦌, ∃ φ : (⟨2⟩ : OrderedMap) ⟶ ⟨1⟩,
      spaceEdge η.1 = ComposableArrows.mk₁ φ ∧ φ.map = FinPtd.fold.{0} 2)
    {a : Fin 2 → M} {z : M}
    (hz : ∀ b, push (order b) a (0 : Fin 1) ≤ z) :
    ∃ h : Δ[1] ⊗ (S : SSet.{0}) ⟶ nerve (MonoidFam M),
      h ≫ q M = (Δ[1] ◁ S.ι) ≫ homSpaceCylinder (𝟙 _) ∧
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h =
        const (ComposableArrows.mk₀ ⟨⟨2⟩, a⟩) ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ h =
        const (obj z) ≫ (underlying (q M ≫ r)).ι ∧
      ((∀ b, push (order b) a (0 : Fin 1) = z) →
        ∀ η, IsCoCartesianEdge (q M) (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const η) ≫ h))) := by
  let A : MonoidFam M := ⟨⟨2⟩, a⟩
  let B : MonoidFam M := ⟨⟨1⟩, fun _ => z⟩
  let Bin : SSet.{0} := S
  let b : Δ[1] ⊗ Bin ⟶ nerve OrderedMap :=
    (Δ[1] ◁ S.ι) ≫ homSpaceCylinder (𝟙 _)
  let χ : (Δ[1] ⊗ Bin : SSet.{0}) _⦋0⦌ → MonoidFam M := fun t =>
    if stdSimplex.obj₀Equiv t.1 = 0 then A else B
  have hmap : ∀ {s t : (Δ[1] ⊗ Bin : SSet.{0}) _⦋0⦌} (e : SSet.Edge s t), ∃ f : χ s ⟶ χ t,
      ComposableArrows.mk₁ ((MonoidFam.proj M).map f) = b.app _ e.edge := by
    intro s t e
    obtain ⟨⟨t₁, t₂⟩, hs, ht⟩ := e
    subst hs ht
    change ∃ f : χ ((Δ[1] : SSet.{0}).δ 1 t₁, Bin.δ 1 t₂) ⟶
      χ ((Δ[1] : SSet.{0}).δ 0 t₁, Bin.δ 0 t₂), _ = b.app _ (t₁, t₂)
    obtain ⟨i, rfl⟩ := stdSimplex.objMk₁_surjective t₁
    fin_cases i
    · refine ⟨eqToHom rfl, Eq.trans ?_ (homSpaceCylinder_app_one (𝟙 _) t₂.1).symm⟩
      exact (nerve.σ₀_mk₀_eq _).symm
    · obtain ⟨φ, hφ, hφm⟩ := hS (Bin.δ 1 t₂)
      refine ⟨(⟨φ, fun j => ?_⟩ : A ⟶ B), ((homSpaceCylinder_app_source t₂.1).trans hφ).symm⟩
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
      rcases eq_order hφm with rfl | rfl
      exacts [hz false, hz true]
    · refine ⟨eqToHom rfl, Eq.trans ?_ (homSpaceCylinder_app_zero (𝟙 _) t₂.1).symm⟩
      exact (nerve.σ₀_mk₀_eq _).symm
  obtain ⟨h, hq, hv⟩ := exists_lift_faithful (MonoidFam.proj M) b χ hmap
  have hv' : ∀ (i : Fin 2) (η : Bin _⦋0⦌),
      (lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Bin) ≫ h).app _ η =
        ComposableArrows.mk₀ (if i = 0 then A else B) := fun i η => by
    refine (hv _).trans (congrArg ComposableArrows.mk₀ ?_)
    change (if stdSimplex.obj₀Equiv ((const (stdSimplex.obj₀Equiv.symm i) : Bin ⟶ Δ[1]).app _ η) = 0
      then A else B) = _
    rw [InfinityCat.const_app_vertex, Equiv.apply_symm_apply]
  have hends : ∀ (i : Fin 2), lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Bin) ≫ b =
      const (if i = 0 then two else one) := fun i => by
    fin_cases i
    · exact (congrArg (S.ι ≫ ·)
        (lift_const_zero_homSpaceCylinder (𝟙 _))).trans (comp_const _ _)
    · exact (congrArg (S.ι ≫ ·)
        (lift_const_one_homSpaceCylinder (𝟙 _))).trans (comp_const _ _)
  refine ⟨h, hq, hom_ext_faithful (MonoidFam.proj M) (fun η => ?_) ?_,
    hom_ext_faithful (MonoidFam.proj M) (fun η => (hv' 1 η).trans ?_) ?_, fun heq η => ?_⟩
  · have hc := InfinityCat.const_app_vertex (K := nerve (MonoidFam M)) (X := Bin)
      (ComposableArrows.mk₀ A) η
    exact (hv' 0 η).trans hc.symm
  · rw [Category.assoc, hq, hends 0]
    refine Eq.trans ?_ (const_comp _ _).symm
    exact congrArg const (ComposableArrows.ext₀ rfl)
  · exact (congrArg Subtype.val (InfinityCat.const_app_vertex (obj z) η)).symm
  · rw [Category.assoc, hq, hends 1, Category.assoc]
    refine Eq.trans ?_ (const_comp _ _).symm
    exact congrArg const (ComposableArrows.ext₀ rfl)
  · obtain ⟨A', B', f, hf⟩ :=
      ComposableArrows.mk₁_surjective (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const η) ≫ h))
    obtain ⟨φ, hφ, hφm⟩ := hS η
    obtain ⟨e1, e0⟩ := δ_component h η
    replace e1 := (congrArg ((nerve (MonoidFam M)).δ 1) hf.symm).trans (e1.trans (hv' 0 η))
    replace e0 := (congrArg ((nerve (MonoidFam M)).δ 0) hf.symm).trans (e0.trans (hv' 1 η))
    obtain rfl : A' = A := congrArg (fun s : ComposableArrows (MonoidFam M) 0 => s.obj 0) e1
    obtain rfl : B' = B := congrArg (fun s : ComposableArrows (MonoidFam M) 0 => s.obj 0) e0
    have hqe : ComposableArrows.mk₁ ((MonoidFam.proj M).map f) = ComposableArrows.mk₁ φ := by
      rw [← nerveMap_app_mk₁, ← hf, ← hφ]
      exact congrArg (fun k => k.app (op ⦋1⦌)
        ((lift (𝟙 Δ[1]) (const η)).app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))))) hq
    obtain ⟨_, _, hfe⟩ := (mk₁_eq_mk₁_iff _ _).1 hqe
    have hf1 : f.1 = φ := hfe.trans ((Category.id_comp _).trans (Category.comp_id _))
    rw [hf, isCoCartesianEdge_q_iff, hf1]
    funext j
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
    rcases eq_order hφm with rfl | rfl
    exacts [heq false, heq true]


/-- A coCartesian lift of the evaluation has the product in the order of each operation as its
value. -/
theorem app_eq_of_family {S : ((nerve OrderedMap).homSpace two one).Subcomplex} {a : Fin 2 → M}
    {T : (S : SSet.{0}) ⟶ (underlying (q M ≫ r) : SSet.{0})}
    {h : Δ[1] ⊗ (S : SSet.{0}) ⟶ nerve (MonoidFam M)}
    (hq : h ≫ q M = (Δ[1] ◁ S.ι) ≫ homSpaceCylinder (𝟙 _))
    (h0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h =
      const (ComposableArrows.mk₀ ⟨⟨2⟩, a⟩))
    (h1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ h = T ≫ (underlying (q M ≫ r)).ι)
    (hco : ∀ η, IsCoCartesianEdge (q M) (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const η) ≫ h)))
    (η : (S : SSet.{0}) _⦋0⦌) (φ : (⟨2⟩ : OrderedMap) ⟶ ⟨1⟩)
    (hφ : spaceEdge η.1 = ComposableArrows.mk₁ φ) :
    T.app _ η = obj (push φ a (0 : Fin 1)) := by
  obtain ⟨A, B, f, hf⟩ :=
    ComposableArrows.mk₁_surjective (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const η) ≫ h))
  obtain ⟨e1, e0⟩ := δ_component h η
  have e1' : (nerve (MonoidFam M)).δ 1 (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₀ ⟨⟨2⟩, a⟩ :=
    (congrArg ((nerve (MonoidFam M)).δ 1) hf.symm).trans (e1.trans
      ((congrArg (fun k => k.app (op ⦋0⦌) η) h0).trans (InfinityCat.const_app_vertex _ _)))
  have e0' : (nerve (MonoidFam M)).δ 0 (ComposableArrows.mk₁ f) = (T.app _ η).1 :=
    (congrArg ((nerve (MonoidFam M)).δ 0) hf.symm).trans (e0.trans
      (congrArg (fun k => k.app (op ⦋0⦌) η) h1))
  obtain rfl : A = ⟨⟨2⟩, a⟩ :=
    congrArg (fun s : ComposableArrows (MonoidFam M) 0 => s.obj 0) e1'
  have hqe : ComposableArrows.mk₁ ((MonoidFam.proj M).map f) = ComposableArrows.mk₁ φ := by
    rw [← nerveMap_app_mk₁, ← hf, ← hφ]
    exact congrArg (fun k => k.app (op ⦋1⦌)
      ((lift (𝟙 Δ[1]) (const η)).app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))))) hq
  obtain ⟨_, hB, hfe⟩ := (mk₁_eq_mk₁_iff _ _).1 hqe
  obtain ⟨⟨l⟩, b⟩ := B
  obtain rfl : l = 1 := congrArg OrderedMap.card hB
  have hf1 : f.1 = φ := hfe.trans ((Category.id_comp _).trans (Category.comp_id _))
  have hb : push φ a = b := hf1 ▸ (isCoCartesianEdge_q_iff f).1 (hf ▸ hco η)
  refine Subtype.ext ?_
  change (T.app _ η).1 = ComposableArrows.mk₀ _
  refine e0'.symm.trans (ComposableArrows.ext₀ ?_)
  change (⟨⟨1⟩, b⟩ : MonoidFam M) = _
  rw [← hb]
  exact congrArg (MonoidFam.mk ⟨1⟩) (funext fun j => congrArg _ (Subsingleton.elim _ _))

/-- A map to the fibre over one point that is naturally equivalent to a constant map has that
value at every vertex. -/
theorem app_eq_of_areNaturallyEquivalent {X : SSet.{0}}
    {T : X ⟶ (underlying (q M ≫ r) : SSet.{0})} {z : (underlying (q M ≫ r) : SSet.{0}) _⦋0⦌}
    (hTz : AreNaturallyEquivalent T (const z)) (η : X _⦋0⦌) : T.app _ η = z := by
  obtain ⟨H, hH0, hH1, hinv⟩ := hTz
  obtain ⟨g, l, ⟨cg⟩, -⟩ := hinv η
  have hs : (underlying (q M ≫ r) : SSet.{0}).δ 1
      (SSet.yonedaEquiv (lift (const η) (𝟙 Δ[1]) ≫ H)) = T.app _ η := by
    exact (δ_one_component H η).trans (congrArg (fun k => k.app (op ⦋0⦌) η) hH0)
  have ht : (underlying (q M ≫ r) : SSet.{0}).δ 0
      (SSet.yonedaEquiv (lift (const η) (𝟙 Δ[1]) ≫ H)) = z := by
    exact (δ_zero_component H η).trans ((congrArg (fun k => k.app (op ⦋0⦌) η) hH1).trans
      (InfinityCat.const_app_vertex _ _))
  refine hs.symm.trans (Eq.trans ?_ ht)
  exact eq_of_edges (SSet.Edge.mk' _) g

/-- An object over two points with inert coCartesian edges to two elements is their pair. -/
theorem eq_pair_of_inert {n : ℕ} {a : Fin n → M} {c d : M}
    (he : ∀ i : Fin 2, ∃ e : (nerve (MonoidFam M)) _⦋1⦌,
      (nerve (MonoidFam M)).δ 1 e = ComposableArrows.mk₀ ⟨⟨n⟩, a⟩ ∧
        (nerve (MonoidFam M)).δ 0 e = (![obj c, obj d] i).1 ∧
        (q M ≫ r).app _ e = (NFin.rho.{0} 2 i).edge ∧ IsCoCartesianEdge (q M ≫ r) e) :
    (ComposableArrows.mk₀ ⟨⟨n⟩, a⟩ : (nerve (MonoidFam M)) _⦋0⦌) =
      ComposableArrows.mk₀ ⟨⟨2⟩, ![c, d]⟩ := by
  have hn : n = 2 := by
    obtain ⟨e, h₁, -, h₂, -⟩ := he 0
    obtain ⟨A, B, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain rfl : A = ⟨⟨n⟩, a⟩ :=
      congrArg (fun s : ComposableArrows (MonoidFam M) 0 => s.obj 0) h₁
    have h₂' : ComposableArrows.mk₁ ((MonoidFam.proj M ⋙ OrderedMap.forget).map f) =
        (NFin.rho.{0} 2 0).edge :=
      (nerveMap_app_mk₁ (MonoidFam.proj M ⋙ OrderedMap.forget) f).symm.trans h₂
    obtain ⟨hA, -, -⟩ := (mk₁_eq_mk₁_iff _ _).1 h₂'
    exact congrArg FinPtd.card hA
  subst hn
  refine congrArg (fun a' : Fin 2 → M => ComposableArrows.mk₀ (⟨⟨2⟩, a'⟩ : MonoidFam M))
    (funext fun i => ?_)
  obtain ⟨e, h₁, h₀, h₂, h₃⟩ := he i
  obtain ⟨f, rfl, -⟩ := exists_of_edge_rho a h₁ h₂ h₃
  refine obj_injective (M := M) (Subtype.ext (Eq.trans ?_ (h₀.trans ?_)))
  · exact ComposableArrows.ext₀ rfl
  · fin_cases i <;> rfl

end CommutingObjectsSanity

end InfinityCat
