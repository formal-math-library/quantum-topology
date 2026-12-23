import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.RelativeColimitEdge
import Canon.Lemmas.InfinityCat.TransportComparison

/-!
# Transports that preserve colimits keep cones colimits

For a coCartesian fibration over a quasicategory whose fibres have colimits of a shape,
preserved by some functor associated to each edge, every diagram in a fibre has a cone which is a
colimit cocone there and transports of such cones are colimit cocones (Lurie, *Higher topos
theory*, Proposition 4.3.1.10).

## Main results

* `InfinityCat.relativeCones.exists_isColimitInFibre`
* `InfinityCat.relativeCones.exists_homotopy_of_isCoCartesianPath`
* `InfinityCat.relativeCones.isColimitInFibre_of_isCoCartesianPath`, and its form
  `InfinityCat.relativeCones.isColimitInFibre_of_isCoCartesianPath_of_map` for one cone
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet

namespace InfinityCat.relativeCones

variable {S X L : SSet.{u}} {q : X ⟶ S}

/-- Diagrams in a fibre with colimits are under cones which are colimit cocones in the fibre. -/
theorem exists_isColimitInFibre
    (hcol : ∀ s, HasColimitsOfShape L (fibre q s : SSet.{u}))
    (w : (relativeDiagrams q L) _⦋0⦌) :
    ∃ z, (toDiagrams q L).app _ z = w ∧ IsColimitInFibre z := by
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let W : (Δ[0] : SSet.{u}) ⟶ relativeDiagrams q L := SSet.yonedaEquiv.symm w
  let s : S _⦋0⦌ := SSet.yonedaEquiv (relativeDiagrams.base W)
  have hW : relativeDiagrams.base W = const s :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const s).symm
  have hd : (lift (𝟙 L) (const pt) ≫ relativeDiagrams.diagram W) ≫ q = const s := by
    rw [Category.assoc, relativeDiagrams.diagram_comp, lift_snd_assoc, hW, comp_const]
  obtain ⟨h, x, h₀, hh⟩ := hcol s (Subcomplex.lift _ (range_le_fibre _ _ _ hd))
  obtain ⟨hx, -⟩ := id hh
  obtain ⟨c, hcone, hapex⟩ := exists_hom (p := q) (L := L) (T := Δ[0])
    (fst L Δ[0] ▷ Δ[1] ≫ h ≫ (fibre q s).ι) (const x.1)
    (by
      rw [ι₁_comp_assoc, ← Category.assoc ι₁, hx, const_comp, comp_const, comp_const]
      rfl)
    (by
      simp only [Category.assoc, fibre_ι_comp, comp_const, const_comp]
      rw [(vertex_mem_fibre_iff q s x.1).1 x.2])
  have hcd : c ≫ toDiagrams q L = W := by
    refine relativeDiagrams.hom_ext ?_ ?_
    · rw [diagram_comp_toDiagrams, hcone, ι₀_comp_assoc, ← Category.assoc ι₀, h₀,
        Subcomplex.lift_ι, ← Category.assoc, comp_lift, comp_const, Category.comp_id]
      ext m ⟨l, t⟩
      exact congrArg (fun z => (relativeDiagrams.diagram W).app m (l, z))
        (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
    · rw [base_comp_toDiagrams, hapex, hW, const_comp,
        (vertex_mem_fibre_iff q s x.1).1 x.2]
  have hz : coneAt (c.app _ pt) = h ≫ (fibre q s).ι := by
    rw [coneAt_app, hcone, ← comp_whiskerRight_assoc, lift_fst]
    ext m ⟨l, t⟩
    rfl
  have hza : apexAt (c.app _ pt) = x.1 :=
    (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ X => φ.app _ pt) hapex).trans (const_app_vertex _ _)
  refine ⟨c.app _ pt, ?_, fun s' h' x' hh' hx' => ?_⟩
  · refine (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ relativeDiagrams q L => φ.app _ pt) hcd).trans ?_
    refine (congrArg (W.app _)
      (SSet.stdSimplex.ext pt _ fun _ => Subsingleton.elim (α := Fin 1) _ _)).trans
      (Equiv.apply_symm_apply SSet.yonedaEquiv w)
  · obtain rfl : s = s' := by
      rw [← (vertex_mem_fibre_iff q s x.1).1 x.2, ← hza, ← hx']
      exact (vertex_mem_fibre_iff q s' x'.1).1 x'.2
    obtain rfl : h' = h := (cancel_mono (fibre q s).ι).1 (hh'.trans hz)
    obtain rfl : x' = x := Subtype.ext (hx'.trans hza)
    exact hh

/-- **A transport of a cone is compared with the composite of the cone and an associated
functor**: in the fibre at the end they are joined by an invertible homotopy. -/
theorem exists_homotopy_of_isCoCartesianPath [SSet.Quasicategory S]
    (hq : IsCoCartesianFibration q)
    (c : Δ[1] ⟶ relativeCones q L) (hc : IsCoCartesianPath c) {s t : S _⦋0⦌}
    (fe : Edge s t) (hfe : fe.edge = SSet.yonedaEquiv (apex c ≫ q))
    {F : (fibre q s : SSet.{u}) ⟶ fibre q t} (hF : IsAssociatedFunctor q fe F)
    {k₀ : L ⊗ Δ[1] ⟶ (fibre q s : SSet.{u})} {x₀ : (fibre q s : SSet.{u}) _⦋0⦌}
    (hk₀ι : k₀ ≫ (fibre q s).ι = coneAt (c.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hx₀ : x₀.1 = apexAt (c.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hk₀ : ι₁ ≫ k₀ = const x₀)
    {h : L ⊗ Δ[1] ⟶ (fibre q t : SSet.{u})} {x : (fibre q t : SSet.{u}) _⦋0⦌}
    (hh : h ≫ (fibre q t).ι = coneAt (c.app _ (stdSimplex.obj₀Equiv.symm 1)))
    (hx : x.1 = apexAt (c.app _ (stdSimplex.obj₀Equiv.symm 1))) :
    ∃ (M : (L ⊗ Δ[1]) ⊗ Δ[1] ⟶ (fibre q t : SSet.{u})) (me : Edge x (F.app _ x₀)),
      IsInvertibleTransformation M ∧ IsInvertibleEdge me ∧ ι₀ ≫ M = h ∧ ι₁ ≫ M = k₀ ≫ F ∧
        ι₁ ▷ Δ[1] ≫ M = snd _ _ ≫ SSet.yonedaEquiv.symm me.edge := by
  have := hq.1
  obtain ⟨hcA, hcE⟩ := hc
  let f : Δ[1] ⟶ S := apex c ≫ q
  obtain ⟨a₀, ha₀⟩ := x₀
  obtain rfl : a₀ = apexAt (c.app _ (stdSimplex.obj₀Equiv.symm 0)) := hx₀
  let x₀ : (fibre q s : SSet.{u}) _⦋0⦌ := ⟨_, ha₀⟩
  have ht : f.app _ (stdSimplex.obj₀Equiv.symm 1) = t := by
    rw [← fe.tgt_eq, hfe]
    exact ((yonedaEquiv_symm_app_one _).symm.trans (by rw [Equiv.symm_apply_apply])).symm
  obtain ⟨Φ, ⟨hΦq, hΦe⟩, hΦ₀, hΦ₁⟩ := hF
  have hΦf : Φ ≫ q = snd _ _ ≫ f := by
    rw [hΦq, hfe, Equiv.symm_apply_apply]
  -- the apexes
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let A₁ : Δ[1] ⊗ Δ[0] ⟶ X := fst _ _ ≫ apex c
  let A₂ : Δ[1] ⊗ Δ[0] ⟶ X := lift (const x₀) (fst _ _) ≫ Φ
  let S₀ : (Δ[0] : SSet.{u}).Subcomplex := ⊥
  obtain ⟨la, hlap, hla₀, hla₁, hla₂, -, hlae⟩ := exists_transport_comparison hq S₀ f A₁ A₂
    (Category.assoc _ _ _)
    (by rw [Category.assoc, hΦf, lift_snd_assoc])
    (by
      ext m y
      refine Eq.trans ?_ (congrArg (fun φ : (fibre q s : SSet.{u}) ⟶ X =>
        φ.app m ((const x₀ : Δ[1] ⊗ Δ[0] ⟶ _).app m (endSimplex m 0, y))) hΦ₀).symm
      exact NatTrans.naturality_apply (apex c) _ _)
    (fun k => by
      convert hcA using 2
      rw [← Category.assoc, lift_fst, Category.id_comp])
    (fun k => by
      convert hΦe x₀ using 2
      rw [← Category.assoc, comp_lift, comp_const, lift_fst])
    (Δ[1] ◁ (S₀.ι ▷ Δ[1]) ≫ Δ[1] ◁ fst _ _ ≫ A₁)
    (by simp only [A₁, f, Category.assoc, whiskerLeft_fst_assoc])
    (by ext m ⟨y, θ⟩; exact y.2.elim)
    (fun m r y => y.2.elim) (fun m r y => y.2.elim)
  -- the cocones
  let G₁ : Δ[1] ⊗ (L ⊗ Δ[1]) ⟶ X :=
    lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry (c ≫ pullback.fst _ _)
  let G₂ : Δ[1] ⊗ (L ⊗ Δ[1]) ⟶ X := lift (snd _ _ ≫ k₀) (fst _ _) ≫ Φ
  let S₁ : (L ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    (Subcomplex.ofSimplex (stdSimplex.obj₀Equiv.symm 1)).preimage (snd L Δ[1])
  have hS₁ : ∀ {m} (y : (S₁ : SSet.{u}).obj m), y.1.2 = endSimplex m 1 := fun {m} y => by
    obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 y.2
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    change stdSimplex.asOrderHom ((snd L Δ[1]).app m y.1) i = 1
    rw [← hφ]
    rfl
  have hG₁q : G₁ ≫ q = fst _ _ ≫ f := by
    have e := cylinderSwapInv L Δ[1] ≫= cone_comp c
    rw [cone, Category.assoc, reassoc_of% (cylinderSwapInv_cylinderSwap L Δ[1])] at e
    rw [Category.assoc, e]
    ext m ⟨r, ⟨l, y⟩⟩
    rfl
  have hG₁₀ : ∀ m (y : (L ⊗ Δ[1] : SSet.{u}).obj m),
      G₁.app m (endSimplex m 0, y) = (k₀.app m y).1 := fun m y =>
    (congrArg (fun φ : L ⊗ Δ[1] ⟶ X => φ.app m y)
      (coneAt_app c (stdSimplex.obj₀Equiv.symm 0))).symm.trans
      (congrArg (fun φ : L ⊗ Δ[1] ⟶ X => φ.app m y) hk₀ι).symm
  have hG₁₁ : ∀ m r l, G₁.app m (r, (l, endSimplex m 1)) = (apex c).app m r := fun m r l =>
    congrArg (fun φ : L ⊗ Δ[1] ⟶ X => φ.app m (l, r)) (ι₁_cone c)
  have hG₂₁ : ∀ m r l q₀, G₂.app m (r, (l, endSimplex m 1)) = A₂.app m (r, q₀) := fun m r l q₀ =>
    congrArg (fun w => Φ.app m (w, r))
      (congrArg (fun φ : L ⟶ (fibre q s : SSet.{u}) => φ.app m l) hk₀)
  obtain ⟨lh, hlhp, hlh₀, hlh₁, hlh₂, hlhS, hlhe⟩ := exists_transport_comparison hq S₁ f G₁ G₂
    hG₁q
    (by rw [Category.assoc, hΦf, lift_snd_assoc])
    (by
      ext m y
      exact (hG₁₀ m y).trans
        (congrArg (fun φ : (fibre q s : SSet.{u}) ⟶ X => φ.app m (k₀.app m y)) hΦ₀).symm)
    (fun k => by
      convert hcE k using 2
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst])
    (fun k => by
      convert hΦe (k₀.app _ k) using 2
      rw [← Category.assoc, comp_lift, lift_snd_assoc, lift_fst, const_comp])
    (Δ[1] ◁ lift (const pt) (snd _ _) ≫ la)
    (by rw [Category.assoc, hlap, whiskerLeft_fst_assoc])
    (by
      ext m ⟨y, θ⟩
      refine (congrArg (fun φ : Δ[0] ⊗ Δ[1] ⟶ X => φ.app m
        ((const pt : (S₁ : SSet.{u}) ⊗ Δ[1] ⟶ Δ[0]).app m (y, θ), θ)) hla₀).trans ?_
      obtain ⟨⟨l, e⟩, hy⟩ := y
      obtain rfl : e = endSimplex m 1 := hS₁ ⟨(l, e), hy⟩
      exact (hG₁₁ m _ l).symm)
    (fun m r y => by
      obtain ⟨⟨l, e⟩, hy⟩ := y
      obtain rfl : e = endSimplex m 1 := hS₁ ⟨(l, e), hy⟩
      refine Eq.trans ?_ (hG₁₁ m r l).symm
      exact congrArg (fun φ : Δ[1] ⊗ Δ[0] ⟶ X => φ.app m
        (r, (const pt : (S₁ : SSet.{u}) ⊗ Δ[1] ⟶ Δ[0]).app m (⟨(l, endSimplex m 1), hy⟩,
          endSimplex m 0))) hla₁)
    (fun m r y => by
      obtain ⟨⟨l, e⟩, hy⟩ := y
      obtain rfl : e = endSimplex m 1 := hS₁ ⟨(l, e), hy⟩
      refine Eq.trans ?_ (hG₂₁ m r l
        ((const pt : (S₁ : SSet.{u}) ⊗ Δ[1] ⟶ Δ[0]).app m (⟨(l, endSimplex m 1), hy⟩,
          endSimplex m 1))).symm
      exact congrArg (fun φ : Δ[1] ⊗ Δ[0] ⟶ X => φ.app m
        (r, (const pt : (S₁ : SSet.{u}) ⊗ Δ[1] ⟶ Δ[0]).app m (⟨(l, endSimplex m 1), hy⟩,
          endSimplex m 1))) hla₂)
  -- in the fibre at the end
  have hMa : (intervalEnd 1 _ ≫ la) ≫ q = const t := by
    rw [Category.assoc, hlap, lift_fst_assoc, const_comp, ht]
  have hM : (intervalEnd 1 _ ≫ lh) ≫ q = const t := by
    rw [Category.assoc, hlhp, lift_fst_assoc, const_comp, ht]
  let Ma : Δ[0] ⊗ Δ[1] ⟶ (fibre q t : SSet.{u}) := Subcomplex.lift _ (range_le_fibre _ _ _ hMa)
  let M : (L ⊗ Δ[1]) ⊗ Δ[1] ⟶ (fibre q t : SSet.{u}) :=
    Subcomplex.lift _ (range_le_fibre _ _ _ hM)
  have hMainv := isInvertibleTransformation_of_transport hq.1 la _ hla₀ hlae Ma
    (Subcomplex.lift_ι _ _)
  have hMinv := isInvertibleTransformation_of_transport hq.1 lh _ hlh₀ hlhe M
    (Subcomplex.lift_ι _ _)
  have : Quasicategory (fibre q t : SSet.{u}) := inferInstance
  let me : (fibre q t : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (lift (const pt) (𝟙 Δ[1]) ≫ Ma)
  have hme : ι₁ ▷ Δ[1] ≫ M = snd L Δ[1] ≫ SSet.yonedaEquiv.symm me := by
    rw [Equiv.symm_apply_apply]
    ext m ⟨l, θ⟩
    apply Subtype.ext
    have e := congrArg (fun φ : Δ[1] ⊗ ((S₁ : SSet.{u}) ⊗ Δ[1]) ⟶ X => φ.app m
      (endSimplex m 1, (⟨(l, endSimplex m 1),
        (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, rfl⟩⟩, θ))) hlhS
    exact e
  have hsrc : (fibre q t : SSet.{u}).δ 1 me = x := by
    refine (yonedaEquiv_symm_app_zero me).symm.trans ?_
    rw [Equiv.symm_apply_apply]
    refine Subtype.ext (Eq.trans ?_ hx.symm)
    exact congrArg (fun φ : Δ[1] ⊗ Δ[0] ⟶ X => φ.app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1, pt)) hla₁
  have htgt : (fibre q t : SSet.{u}).δ 0 me = F.app _ x₀ := by
    refine (yonedaEquiv_symm_app_one me).symm.trans ?_
    rw [Equiv.symm_apply_apply]
    refine Subtype.ext ?_
    refine (congrArg (fun φ : Δ[1] ⊗ Δ[0] ⟶ X => φ.app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1, pt)) hla₂).trans ?_
    refine (congrArg (fun w => Φ.app (op ⦋0⦌) (w, stdSimplex.obj₀Equiv.symm 1))
      (const_app_vertex (X := Δ[1] ⊗ Δ[0]) x₀ (stdSimplex.obj₀Equiv.symm 1, pt))).trans ?_
    exact congrArg (fun φ : (fibre q s : SSet.{u}) ⟶ X => φ.app (op ⦋0⦌) x₀) hΦ₁
  have hh' : ι₀ ≫ M = h := by
    rw [← cancel_mono (fibre q t).ι, Category.assoc, Subcomplex.lift_ι, hh, coneAt_app]
    ext m y
    exact congrArg (fun φ : Δ[1] ⊗ (L ⊗ Δ[1]) ⟶ X => φ.app m (endSimplex m 1, y)) hlh₁
  have hhF : ι₁ ≫ M = k₀ ≫ F := by
    rw [← cancel_mono (fibre q t).ι, Category.assoc, Subcomplex.lift_ι, Category.assoc, ← hΦ₁]
    ext m y
    exact congrArg (fun φ : Δ[1] ⊗ (L ⊗ Δ[1]) ⟶ X => φ.app m (endSimplex m 1, y)) hlh₂
  exact ⟨M, Edge.mk me hsrc htgt, hMinv,
    isInvertibleEdge_of_edge_eq (f := Edge.mk' me) rfl (hMainv pt), hh', hhF, hme⟩

/-- **A transport of a cone is a colimit cone** when some functor associated to each edge carries
the cone to a colimit cocone. -/
theorem isColimitInFibre_of_isCoCartesianPath_of_map [SSet.Quasicategory S]
    (hq : IsCoCartesianFibration q) (c : Δ[1] ⟶ relativeCones q L) (hc : IsCoCartesianPath c)
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t) (k : L ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}))
      (x : (fibre q s : SSet.{u}) _⦋0⦌),
      k ≫ (fibre q s).ι = coneAt (c.app _ (stdSimplex.obj₀Equiv.symm 0)) →
      x.1 = apexAt (c.app _ (stdSimplex.obj₀Equiv.symm 0)) →
      ∃ F, IsAssociatedFunctor q f F ∧ IsColimitCocone (k ≫ F) (F.app _ x)) :
    IsColimitInFibre (c.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
  intro t h x hh hx
  have := hq.1
  let f : Δ[1] ⟶ S := apex c ≫ q
  let s : S _⦋0⦌ := f.app _ (stdSimplex.obj₀Equiv.symm 0)
  obtain rfl : t = f.app _ (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← (vertex_mem_fibre_iff q t x.1).1 x.2, hx]
    rfl
  let t := f.app _ (stdSimplex.obj₀Equiv.symm 1)
  let fe : Edge s t := Edge.mk (SSet.yonedaEquiv f)
    ((yonedaEquiv_symm_app_zero _).symm.trans (by rw [Equiv.symm_apply_apply]))
    ((yonedaEquiv_symm_app_one _).symm.trans (by rw [Equiv.symm_apply_apply]))
  -- the cocone at the start, in its fibre
  have hc₀ : coneAt (c.app _ (stdSimplex.obj₀Equiv.symm 0)) ≫ q = const s := by
    rw [coneAt_app, Category.assoc, cone_comp, ← Category.assoc, whiskerRight_fst,
      Category.assoc, lift_snd_assoc, const_comp, comp_const]
  have hx₀ : apexAt (c.app _ (stdSimplex.obj₀Equiv.symm 0)) ∈ (fibre q s).obj _ :=
    (vertex_mem_fibre_iff _ _ _).2 rfl
  let k₀ : L ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}) := Subcomplex.lift _ (range_le_fibre _ _ _ hc₀)
  let x₀ : (fibre q s : SSet.{u}) _⦋0⦌ := ⟨_, hx₀⟩
  obtain ⟨F, hFa, hcolF⟩ := hF fe k₀ x₀ (Subcomplex.lift_ι _ _) rfl
  have hk₀ : ι₁ ≫ k₀ = const x₀ := by
    rw [← cancel_mono (fibre q s).ι, Category.assoc, Subcomplex.lift_ι, const_comp, coneAt_app,
      ι₁_comp_assoc, ι₁_cone, lift_snd_assoc, const_comp]
    rfl
  obtain ⟨M, me, hMinv, hme, hh', hhF, hMme⟩ := exists_homotopy_of_isCoCartesianPath hq c hc fe
    rfl hFa (Subcomplex.lift_ι _ _) (x₀ := x₀) rfl hk₀ hh hx
  have : Quasicategory (fibre q t : SSet.{u}) := inferInstance
  -- both cones, as the two ends of a transformation of maps out of the cone shape
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let Ma : Δ[0] ⊗ Δ[1] ⟶ (fibre q t : SSet.{u}) := snd _ _ ≫ SSet.yonedaEquiv.symm me.edge
  let to₀ : L ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from L
  have hpo := IsPushout.of_hasPushout (ι₁ : L ⟶ L ⊗ Δ[1]) to₀
  obtain ⟨i, j, hij⟩ : ∃ (i : L ⊗ Δ[1] ⟶ Limits.pushout (ι₁ : L ⟶ L ⊗ Δ[1]) to₀)
      (j : (Δ[0] : SSet.{u}) ⟶ _), IsPushout ι₁ to₀ i j := ⟨_, _, hpo⟩
  have hcond : (ι₁ : L ⟶ L ⊗ Δ[1]) ▷ Δ[1] ≫ M = to₀ ▷ Δ[1] ≫ Ma := by
    rw [hMme, whiskerRight_snd_assoc]
  let P := (hij.map (tensorRight (Δ[1] : SSet.{u})))
  let W : Limits.pushout (ι₁ : L ⟶ L ⊗ Δ[1]) to₀ ⊗ Δ[1] ⟶ (fibre q t : SSet.{u}) :=
    P.desc M Ma hcond
  have hWi : i ▷ Δ[1] ≫ W = M := P.inl_desc M Ma hcond
  have hWj : j ▷ Δ[1] ≫ W = Ma := P.inr_desc M Ma hcond
  have hMainv : IsInvertibleTransformation Ma := fun w =>
    isInvertibleEdge_of_edge_eq (f := me) (by
      rw [lift_snd_assoc, Category.id_comp]
      exact (Equiv.apply_symm_apply _ _).symm) hme
  have hWinv : IsInvertibleTransformation W := fun w => by
    obtain ⟨_ | _ | _, y, rfl⟩ := Types.jointly_surjective _
      (hij.map ((evaluation _ _).obj (op ⦋0⦌))).isColimit w
    · refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (congrArg SSet.yonedaEquiv ?_)
        (hMinv ((ι₁ : L ⟶ L ⊗ Δ[1]).app _ y))
      rw [← hWi, ← Category.assoc, lift_whiskerRight, const_comp]
      rfl
    · refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (congrArg SSet.yonedaEquiv ?_)
        (hMinv y)
      rw [← hWi, ← Category.assoc, lift_whiskerRight]
      exact congrArg (fun z => lift z (𝟙 Δ[1]) ≫ W) (SSet.const_comp y i)
    · refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (congrArg SSet.yonedaEquiv ?_)
        (hMainv y)
      rw [← hWj, ← Category.assoc, lift_whiskerRight]
      exact congrArg (fun z => lift z (𝟙 Δ[1]) ≫ W) (SSet.const_comp y j)
  have hix : ι₁ ≫ i = const (j.app _ pt) := by
    rw [hij.w]
    exact (congrArg (· ≫ j) (stdSimplex.isTerminalObj₀.hom_ext to₀ (const pt))).trans
      (const_comp pt j)
  have hj₀ : (ι₀ ≫ W).app _ (j.app _ pt) = x := by
    refine (congrArg (fun φ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ _ =>
      φ.app _ (pt, stdSimplex.obj₀Equiv.symm 0)) hWj).trans ?_
    exact (yonedaEquiv_symm_app_zero _).trans me.src_eq
  have hj₁ : (ι₁ ≫ W).app _ (j.app _ pt) = F.app _ x₀ := by
    refine (congrArg (fun φ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ _ =>
      φ.app _ (pt, stdSimplex.obj₀Equiv.symm 1)) hWj).trans ?_
    exact (yonedaEquiv_symm_app_one _).trans me.tgt_eq
  have key := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent
    (g := ι₀ ≫ W) (g' := ι₁ ≫ W) ⟨W, rfl, rfl, hWinv⟩ hix).2
    (by rw [← ι₁_comp_assoc, hWi, hhF, hj₁]; exact hcolF)
  rwa [← ι₀_comp_assoc, hWi, hh', hj₀] at key

/-- **Transports of colimit cones are colimit cones** when some functor associated to each edge
preserves the colimits. -/
theorem isColimitInFibre_of_isCoCartesianPath [SSet.Quasicategory S]
    (hq : IsCoCartesianFibration q)
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape L F)
    (c : Δ[1] ⟶ relativeCones q L) (hc : IsCoCartesianPath c)
    (h₀ : IsColimitInFibre (c.app _ (stdSimplex.obj₀Equiv.symm 0))) :
    IsColimitInFibre (c.app _ (stdSimplex.obj₀Equiv.symm 1)) :=
  isColimitInFibre_of_isCoCartesianPath_of_map hq c hc fun f k x hk hx =>
    let ⟨F, hFf, hFL⟩ := hF f
    ⟨F, hFf, hFL k x (h₀ _ k x hk hx)⟩

end InfinityCat.relativeCones
