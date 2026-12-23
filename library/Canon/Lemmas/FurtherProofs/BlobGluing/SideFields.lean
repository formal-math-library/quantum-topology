/-
Boundary conditions restrict to a part of the boundary together with the side.
-/
import Canon.Lemmas.FurtherNotions.BoundaryParts
import Canon.Lemmas.FurtherProofs.BlobGluing.CutConditions
import Canon.Lemmas.StatementNotions.PLCollar.Examples

/-!
# Fields on a part of the boundary and the side

The boundary of a cylinder, or of a manifold with a collar, consists of two pieces and a side.  The
second piece is a part of the boundary, whose rest is the union of the first piece and the side, and
boundary conditions restrict to this rest.

## Main results

* `PLBlob.BoundaryPart.exists_restricts`: fields on a part of the boundary and on the rest form a
  field on the boundary.
* `PLBlob.SystemOfFields.IsBoundaryCover.exists_restrictsBd`: boundary conditions restrict to the
  union of the first piece and the side.
* `PLBlob.SystemOfFields.exists_restricts_endPart`,
  `PLBlob.SystemOfFields.exists_restricts_startPart`: the ends of a cylinder.
* `PLBlob.SystemOfFields.exists_restricts_end_side`,
  `PLBlob.SystemOfFields.IsBoundaryCover.restricts_rest_side`: product fields, and fields on a
  manifold with a collar.
-/

open Set PLTopology

noncomputable section

namespace PLBlob

open SystemOfFields

variable {k n : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)} {B Y : Manifold k}

namespace BoundaryPart

variable (p : BoundaryPart X Y)

theorem mem_or_mem (w : X.boundary) : w ∈ range p.restIncl ∨ w ∈ range p.incl :=
  or_iff_not_imp_right.2 fun h => p.range_restIncl ▸ subset_closure h

/-- Fields on a part of the boundary and on the rest that agree where they meet form a field on the
boundary. -/
theorem exists_restricts {ι : Y.bdry → p.rest}
    (hι : ∀ y, p.restIncl (ι y) = p.incl (Y.bdryIncl y)) {r : S.Field p.rest} {x : S.Field Y}
    {d : S.Field Y.bdry} (hr : S.Restricts ι r d) (hx : S.Restricts Y.bdryIncl x d) :
    ∃ b, S.Restricts p.restIncl b r ∧ S.Restricts p.incl b x := by
  obtain ⟨ι', hι', hιr, hιp⟩ := p.exists_corner
  obtain rfl : ι' = ι := funext fun y =>
    p.restIncl_injective (((hιp _ _).2 ⟨y, rfl, rfl⟩).trans (hι y).symm)
  cases k with
  | zero =>
    refine S.exists_sum ⟨p.isPL_restIncl, p.isPL_incl, p.restIncl_injective, p.incl_injective,
      disjoint_left.2 ?_, codisjoint_iff.2 (eq_univ_of_forall p.mem_or_mem)⟩ r x
    rintro _ ⟨x, rfl⟩ ⟨x', h⟩
    obtain ⟨y, -⟩ := (hιp x x').1 h.symm
    exact y.2.elim fun _ h => h.1
  | succ k =>
    obtain ⟨e, e', he, he', hc⟩ := exists_isCover p.isPL_restIncl p.isPL_incl p.restIncl_injective
      p.incl_injective p.mem_or_mem hι' Y.isPL_bdryIncl (fun x y h => Y.bdryIncl_injective
        (p.incl_injective ((hι x).symm.trans ((congrArg _ h).trans (hι y))))) Y.bdryIncl_injective
      hιr Y.bdryIncl_mem_rim hιp
    exact exists_restricts_of_isCover hc (he ▸ hr) (he' ▸ hx)

end BoundaryPart

namespace SystemOfFields.IsBoundaryCover

variable {J : OneBall} {β : B → X} {τ : Y → X} {σ : Y.bdry.cylinder J → X} {ι : Y.bdry → B}
  {s s' : Y.bdry → Y.bdry.cylinder J} (h : IsBoundaryCover β τ σ ι s s') {R : Manifold k}
  {ρ : R → X} (hρ : IsPL ρ) (hρi : Function.Injective ρ) (hρr : range ρ = range β ∪ range σ)
include h hρ hρi hρr

/-- The second piece is a part of the boundary; the first piece and the side are the rest. -/
theorem exists_boundaryPart : ∃ (i : Y → X.boundary) (j : R → X.boundary), X.incl ∘ i = τ ∧
    X.incl ∘ j = ρ ∧ IsPL i ∧ IsPL j ∧ range j = closure (range i)ᶜ := by
  obtain ⟨i, hi, rfl⟩ := exists_incl_comp_eq h.isPL_right fun x =>
    (h.mem_iff _).2 (.inr (.inl ⟨x, rfl⟩))
  obtain ⟨j, hj, rfl⟩ := exists_incl_comp_eq hρ fun x => (h.mem_iff _).2 <|
    (hρr.subset ⟨x, rfl⟩).imp id .inr
  have hB {b : X.boundary} : b ∈ range j ↔ X.incl b ∈ range β ∪ range σ := by
    rw [← hρr, range_comp, X.incl_injective.mem_set_image]
  refine ⟨i, j, rfl, rfl, hi, hj, Subset.antisymm (fun b hb => ?_) (closure_minimal (fun b hb => ?_)
    (isCompact_range hj.continuous).isClosed)⟩
  · by_cases hbi : b ∈ range i
    · obtain ⟨y, rfl⟩ := hbi
      obtain ⟨x, hx⟩ | ⟨q, hq⟩ := hB.1 hb
      · exact absurd hx (h.left_ne_right x y)
      · obtain ⟨z, rfl, rfl⟩ := (h.right_eq_side_iff y q).1 hq.symm
        have : PreconnectedSpace J.carrier := Subtype.preconnectedSpace isPreconnected_Icc
        have : Nontrivial J.carrier := ⟨⟨_, left_mem_Icc.2 J.2.le⟩, ⟨_, right_mem_Icc.2 J.2.le⟩,
          fun h => J.2.ne (congrArg Subtype.val h)⟩
        choose γ hγ using fun t : J.carrier => (h.mem_iff _).2 (.inr (.inr
          ⟨Y.bdry.slice t z, rfl⟩))
        have hc : Continuous γ := by
          have h1 : Continuous fun t : J.carrier => σ (Y.bdry.slice t z) :=
            h.isPL_side.continuous.comp (continuous_induced_rng.2 (continuous_pi <|
              Fin.cases continuous_subtype_val fun _ => continuous_const))
          refine continuous_induced_rng.2 ((continuous_subtype_val.comp h1).congr fun t => ?_)
          exact congrArg Subtype.val (hγ t).symm
        have hz : Y.bdry.slice (Y.bdry.cylinderHeight J (s' z)) z = s' z :=
          Manifold.cylinder_ext rfl (h.isEnd_snd.proj z).symm
        rw [← X.incl_injective ((hγ _).trans ((congrArg σ hz).trans hq))]
        refine map_mem_closure hc (dense_compl_singleton (Y.bdry.cylinderHeight J (s' z)) _)
          fun t ht ⟨y, hy⟩ => ht ?_
        obtain ⟨z', -, hz'⟩ := (h.right_eq_side_iff y _).1 ((congrArg X.incl hy).trans (hγ t))
        obtain rfl : z = z' := (congrArg (Y.bdry.cylinderProj J) hz').trans (h.isEnd_snd.proj z')
        exact congrArg (Y.bdry.cylinderHeight J) hz'
    · exact subset_closure hbi
  · exact hB.2 (((h.mem_iff _).1 ⟨b, rfl⟩).imp id (Or.resolve_left · fun ⟨y, hy⟩ =>
      hb ⟨y, X.incl_injective hy⟩))

/-- A field on the first piece and a product field on the side form a field on their union. -/
theorem exists_restricts {b : S.Field B} {d : S.Field Y.bdry} (hb : S.Restricts ι b d)
    {z : S.Field (Y.bdry.cylinder J)} (hz : S.Restricts (Y.bdry.cylinderProj J) d z) :
    ∃ (u : S.Field R) (β' : B → R) (σ' : Y.bdry.cylinder J → R), ρ ∘ β' = β ∧ ρ ∘ σ' = σ ∧
      S.Restricts β' u b ∧ S.Restricts σ' u z := by
  obtain ⟨β', hβ', hβ⟩ := exists_lift hρ hρi h.isPL_left fun x => hρr.superset (.inl ⟨x, rfl⟩)
  obtain ⟨σ', hσ', hσ⟩ := exists_lift hρ hρi h.isPL_side fun x => hρr.superset (.inr ⟨x, rfl⟩)
  obtain rfl : ρ ∘ β' = β := funext hβ
  obtain rfl : ρ ∘ σ' = σ := funext hσ
  have hcover (w : R) : w ∈ range β' ∨ w ∈ range σ' := (hρr.subset ⟨w, rfl⟩).imp
    (fun ⟨x, hx⟩ => ⟨x, hρi hx⟩) fun ⟨x, hx⟩ => ⟨x, hρi hx⟩
  suffices ∃ u, S.Restricts β' u b ∧ S.Restricts σ' u z by
    obtain ⟨u, hu⟩ := this
    exact ⟨u, β', σ', rfl, rfl, hu⟩
  cases k with
  | zero =>
    have hE : IsEmpty Y.bdry := ⟨fun y => y.2.elim fun _ h => h.1⟩
    obtain ⟨u, hu, hu'⟩ := S.exists_sum (i := β') (j := (isEmptyElim : Y.bdry → R)) ⟨hβ',
      isPL_of_isEmpty _, h.injective_left.of_comp, Function.injective_of_subsingleton _, by
        rw [range_eq_empty (isEmptyElim : Y.bdry → R), range_eq_univ.2 fun w =>
          (hcover w).resolve_right fun ⟨q, _⟩ => hE.false (Y.bdry.cylinderProj J q)]
        exact isCompl_top_bot⟩ b d
    exact ⟨u, hu, (funext fun q => hE.elim (Y.bdry.cylinderProj J q) : _ = σ') ▸
      S.restricts_comp hu' hz⟩
  | succ k =>
    have hιi : Function.Injective ι := fun x y hxy => by
      have h1 := (h.left_eq_side_iff _ _).2 ⟨x, rfl, rfl⟩
      rw [hxy, (h.left_eq_side_iff _ _).2 ⟨y, rfl, rfl⟩] at h1
      exact Function.LeftInverse.injective h.isEnd_fst.proj (h.injective_side h1.symm)
    obtain ⟨e, e', he, he', hc⟩ := exists_isCover hβ' hσ' h.injective_left.of_comp
      h.injective_side.of_comp hcover h.isPL_corner h.isEnd_fst.isPL hιi
      (Function.LeftInverse.injective h.isEnd_fst.proj) h.corner_mem h.isEnd_fst.mem
      fun x q => hρi.eq_iff.symm.trans (h.left_eq_side_iff x q)
    exact exists_restricts_of_isCover hc (he ▸ hb) (he' ▸ S.restricts_of_comp h.isEnd_fst.isPL hz
      ((funext h.isEnd_fst.proj : Y.bdry.cylinderProj J ∘ s = id) ▸ S.restricts_id d))

/-- A boundary condition restricts to the union of the first piece and the side. -/
theorem exists_restrictsBd {b : S.Field B} {a : S.Field Y} {d : S.Field Y.bdry}
    {c : S.Field X.boundary} (hc : c ∈ S.boundaryConditions J β τ σ b a d) :
    ∃ (u : S.Field R) (β' : B → R) (σ' : Y.bdry.cylinder J → R), ρ ∘ β' = β ∧ ρ ∘ σ' = σ ∧
      S.Restricts β' u b ∧
        (∃ z, S.Restricts (Y.bdry.cylinderProj J) d z ∧ S.Restricts σ' u z) ∧
          S.RestrictsBd ρ c u := by
  obtain ⟨⟨β₀, hβ₀, hb⟩, ⟨τ₀, hτ₀, ha⟩, z, hz, σ₀, hσ₀, hcz⟩ := id hc
  have hzd {t : Y.bdry → Y.bdry.cylinder J} (ht : IsEnd t) : S.Restricts t z d :=
    S.restricts_of_comp ht.isPL hz
      ((funext ht.proj : Y.bdry.cylinderProj J ∘ t = id) ▸ S.restricts_id d)
  have hbd : S.Restricts ι b d := by
    refine S.restricts_of_comp h.isPL_corner hb ((?_ : σ₀ ∘ s = β₀ ∘ ι) ▸
      S.restricts_comp hcz (hzd h.isEnd_fst))
    exact funext fun y => X.incl_injective ((congrFun hσ₀ _).trans
      (((h.left_eq_side_iff _ _).2 ⟨y, rfl, rfl⟩).symm.trans (congrFun hβ₀ _).symm))
  have had : S.Restricts Y.bdryIncl a d := by
    refine S.restricts_of_comp Y.isPL_bdryIncl ha ((?_ : σ₀ ∘ s' = τ₀ ∘ Y.bdryIncl) ▸
      S.restricts_comp hcz (hzd h.isEnd_snd))
    exact funext fun y => X.incl_injective ((congrFun hσ₀ _).trans
      (((h.right_eq_side_iff _ _).2 ⟨y, rfl, rfl⟩).symm.trans (congrFun hτ₀ _).symm))
  obtain ⟨u, β', σ', rfl, rfl, hu, huz⟩ := h.exists_restricts hρ hρi hρr hbd hz
  obtain ⟨i, j, rfl, rfl, hi, hj, hij⟩ := h.exists_boundaryPart hρ hρi hρr
  let p : BoundaryPart X Y := ⟨i, hi, h.injective_right.of_comp, R, j, hj, hρi.of_comp, hij⟩
  obtain ⟨e, he⟩ := FurtherNotions.BoundaryParts.exists_homeo_rest p hj hρi.of_comp hij
  obtain ⟨c', hu', ha'⟩ := p.exists_restricts (ι := e ∘ σ' ∘ s') (fun y => (he _).trans
    (X.incl_injective ((h.right_eq_side_iff _ _).2 ⟨y, rfl, rfl⟩).symm))
    (S.restricts_comp (S.restricts_map e u) (S.restricts_comp huz (hzd h.isEnd_snd))) had
  replace hu' := (funext he : p.restIncl ∘ e = j) ▸ S.restricts_comp hu' (S.restricts_map e u)
  obtain rfl := subsingleton_boundaryConditions (fun q => (h.mem_iff q).1) b a d hc
    ⟨⟨j ∘ β', rfl, S.restricts_comp hu' hu⟩, ⟨i, rfl, ha'⟩, z, hz, j ∘ σ', rfl,
      S.restricts_comp hu' huz⟩
  exact ⟨u, β', σ', rfl, rfl, hu, ⟨z, hz, huz⟩, j, rfl, hu'⟩

/-- The second piece is a part of the boundary, and boundary conditions restrict to the rest. -/
theorem exists_restrictsBd_rest {b : S.Field B} {a : S.Field Y} {d : S.Field Y.bdry}
    {c : S.Field X.boundary} (hc : c ∈ S.boundaryConditions J β τ σ b a d) :
    ∃ (p : BoundaryPart X Y) (r : S.Field p.rest), X.incl ∘ p.incl = τ ∧
      S.Restricts p.restIncl c r := by
  obtain ⟨u, -, -, -, -, -, -, f, rfl, hu⟩ := h.exists_restrictsBd hρ hρi hρr hc
  obtain ⟨i, j, rfl, hj, hi, hj', hij⟩ := h.exists_boundaryPart hρ hρi hρr
  obtain rfl : j = f := X.incl_injective.comp_left hj
  let p : BoundaryPart X Y := ⟨i, hi, h.injective_right.of_comp, R, j, hj', hρi.of_comp, hij⟩
  obtain ⟨e, he⟩ := FurtherNotions.BoundaryParts.exists_homeo_rest p hj' hρi.of_comp hij
  have he' : j ∘ e.symm = p.restIncl := funext fun x =>
    (he _).symm.trans (congrArg _ (e.apply_symm_apply x))
  exact ⟨p, S.map e u, rfl, he' ▸ S.restricts_comp hu (S.restricts_map_symm e u)⟩

end SystemOfFields.IsBoundaryCover

namespace SystemOfFields

section Cylinder

variable {Y : Manifold k} {J : OneBall} {x y : S.Field Y} {d : S.Field Y.bdry}

theorem isBoundaryCover_cylinder_symm (Y : Manifold k) (J : OneBall) :
    IsBoundaryCover (Y.cylinderEnd J) (Y.cylinderStart J) (Y.cylinderSide J) Y.bdryIncl
      (Y.bdry.cylinderEnd J) (Y.bdry.cylinderStart J) :=
  have h := isBoundaryCover_cylinder Y J
  ⟨h.isPL_right, h.isPL_left, h.isPL_side, h.injective_right, h.injective_left, h.injective_side,
    fun q => (h.mem_iff q).trans or_left_comm, fun x y hxy => h.left_ne_right y x hxy.symm,
    h.isPL_corner, h.corner_mem, h.isEnd_snd, h.isEnd_fst, h.right_eq_side_iff, h.left_eq_side_iff⟩

/-- The second end of a cylinder is a part of the boundary, and boundary conditions restrict to the
rest. -/
theorem exists_restricts_endPart {c : S.Field (Y.cylinder J).boundary}
    (hc : c ∈ S.boundaryConditions J (Y.cylinderStart J) (Y.cylinderEnd J) (Y.cylinderSide J)
      x y d) : ∃ (p : BoundaryPart (Y.cylinder J) Y) (r : S.Field p.rest),
        Manifold.incl _ ∘ p.incl = Y.cylinderEnd J ∧ S.Restricts p.restIncl c r := by
  obtain ⟨R, ρ, hρ, hρi, hρr⟩ := Y.exists_side_union J (m := ⟨_, left_mem_Icc.2 J.2.le⟩) (.inl rfl)
  exact (isBoundaryCover_cylinder Y J).exists_restrictsBd_rest hρ hρi hρr hc

/-- The first end of a cylinder is a part of the boundary, and boundary conditions restrict to the
rest. -/
theorem exists_restricts_startPart {c : S.Field (Y.cylinder J).boundary}
    (hc : c ∈ S.boundaryConditions J (Y.cylinderStart J) (Y.cylinderEnd J) (Y.cylinderSide J)
      x y d) : ∃ (p : BoundaryPart (Y.cylinder J) Y) (r : S.Field p.rest),
        Manifold.incl _ ∘ p.incl = Y.cylinderStart J ∧ S.Restricts p.restIncl c r := by
  obtain ⟨R, ρ, hρ, hρi, hρr⟩ := Y.exists_side_union J (m := ⟨_, right_mem_Icc.2 J.2.le⟩) (.inr rfl)
  exact (isBoundaryCover_cylinder_symm Y J).exists_restrictsBd_rest hρ hρi hρr
    ⟨hc.2.1, hc.1, hc.2.2⟩

/-- A product field restricts to one end and the side of a cylinder. -/
theorem exists_restricts_end_side {R : Manifold k} {ρ : R → Y.cylinder J} (hρ : IsPL ρ)
    (hρi : Function.Injective ρ) {t : Y → Y.cylinder J} (ht : IsEnd t)
    (hρr : range ρ = range t ∪ range (Y.cylinderSide J)) (hk : k - 1 < n)
    (hd : S.Restricts Y.bdryIncl y d) {z : S.Field (Y.cylinder J)}
    (hz : S.Restricts (Y.cylinderProj J) y z) : ∃ u, S.Restricts ρ z u := by
  have h (s : Y → Y.cylinder J) (hs : IsEnd s) : S.Restricts s z y :=
    S.restricts_of_comp hs.isPL hz ((funext hs.proj : Y.cylinderProj J ∘ s = id) ▸ S.restricts_id y)
  obtain ⟨v, hv⟩ := S.exists_restricts_product hk (.inl (Y.bdry.isProduct_cylinderProj J)) d
  have hb := bd_mem_cylinder_iff.2 ⟨h _ (.inl rfl), h _ (.inr rfl), v, hv,
    S.restricts_of_comp (Y.isPL_cylinderSide _) hz (S.restricts_comp (f := Y.bdryIncl) hd hv)⟩
  suffices ∃ u, S.RestrictsBd ρ (S.bd z) u from this.imp fun u hu => hu.restricts
  obtain rfl | rfl := ht
  · obtain ⟨u, -, -, -, -, -, -, hu⟩ :=
      (isBoundaryCover_cylinder Y J).exists_restrictsBd hρ hρi hρr hb
    exact ⟨u, hu⟩
  · obtain ⟨u, -, -, -, -, -, -, hu⟩ :=
      (isBoundaryCover_cylinder_symm Y J).exists_restrictsBd hρ hρi hρr ⟨hb.2.1, hb.1, hb.2.2⟩
    exact ⟨u, hu⟩

end Cylinder

section Collar

variable {M : Manifold (k + 1)} {Y R : Manifold k} (p : BoundaryPart M Y) {J : OneBall} {m : ℝ}
  {hm : m = J.1.fst ∨ m = J.1.snd} {r : S.Field p.rest} {x : S.Field Y} {d : S.Field Y.bdry}

theorem isBoundaryCover_right {ι : Y.bdry → p.rest}
    (hι : ∀ y, p.restIncl (ι y) = p.incl (Y.bdryIncl y)) :
    IsBoundaryCover (p.collarRest J (.inl rfl)) (p.collarCylinder J (.inl rfl) ∘ Y.cylinderEnd J)
      (p.collarCylinder J (.inl rfl) ∘ Y.cylinderSide J) ι (Y.bdry.cylinderStart J)
      (Y.bdry.cylinderEnd J) :=
  isBoundaryCover_collar p hι (e := Y.cylinderEnd J) (.inr rfl) (.inl rfl) (.inr rfl)
    (fun _ => rfl) (fun _ => J.2.ne') (isBoundaryCover_cylinder Y J).right_eq_side_iff
    fun _ => p.mem_range_collar_right_incl

theorem isBoundaryCover_left {ι : Y.bdry → p.rest}
    (hι : ∀ y, p.restIncl (ι y) = p.incl (Y.bdryIncl y)) :
    IsBoundaryCover (p.collarRest J (.inr rfl)) (p.collarCylinder J (.inr rfl) ∘ Y.cylinderStart J)
      (p.collarCylinder J (.inr rfl) ∘ Y.cylinderSide J) ι (Y.bdry.cylinderEnd J)
      (Y.bdry.cylinderStart J) :=
  isBoundaryCover_collar p hι (e := Y.cylinderStart J) (.inl rfl) (.inr rfl) (.inl rfl)
    (fun _ => rfl) (fun _ => J.2.ne) (isBoundaryCover_cylinder Y J).left_eq_side_iff
    fun _ => p.mem_range_collar_left_incl

variable {p} {ρ : R → p.rest.cylinder J} (hρ : IsPL ρ) (hρi : Function.Injective ρ)
  {w : S.Field (p.collar J m hm)} {z : S.Field (p.rest.cylinder J)}
  (hz : S.Restricts (p.rest.cylinderProj J) r z) {u : S.Field R} (hu : S.Restricts ρ z u)
include hρ hρi hz hu

/-- A field on a manifold with a collar restricts to the rest of the boundary and the side. -/
theorem IsBoundaryCover.restricts_rest_side {ι : Y.bdry → p.rest} {e : Y → Y.cylinder J}
    {s s' : Y.bdry → Y.bdry.cylinder J} (h : IsBoundaryCover (p.collarRest J hm)
      (p.collarCylinder J hm ∘ e) (p.collarCylinder J hm ∘ Y.cylinderSide J) ι s s')
    (hι : ∀ y, p.restIncl (ι y) = p.incl (Y.bdryIncl y)) {t : p.rest → p.rest.cylinder J}
    (ht : IsEnd t) (htm : ∀ x, (p.rest.cylinderHeight J (t x)).1 = m)
    (hρr : range ρ = range t ∪ range (p.rest.cylinderSide J))
    (hw : S.bd w ∈ S.boundaryConditions J (p.collarRest J hm) (p.collarCylinder J hm ∘ e)
      (p.collarCylinder J hm ∘ Y.cylinderSide J) r x d) {j : R → p.collar J m hm}
    (hj : ∀ q, (j q).1 = Fin.cons (p.rest.cylinderHeight J (ρ q)).1
      (M.incl (p.restIncl (p.rest.cylinderProj J (ρ q)))).1) : S.Restricts j w u := by
  obtain ⟨ι', -, hιr, hιp⟩ := p.exists_corner
  obtain rfl : ι' = ι := funext fun y =>
    p.restIncl_injective (((hιp _ _).2 ⟨y, rfl, rfl⟩).trans (hι y).symm)
  -- points of the cylinder on the rest, by their images
  have hext {q q' : p.rest.cylinder J} (h : (Fin.cons (p.rest.cylinderHeight J q).1
      (M.incl (p.restIncl (p.rest.cylinderProj J q))).1 : Fin (M.ambientDim + 1) → ℝ) =
        Fin.cons (p.rest.cylinderHeight J q').1
          (M.incl (p.restIncl (p.rest.cylinderProj J q'))).1) : q = q' :=
    Manifold.cylinder_ext (Subtype.ext (congrFun h (0 : Fin (M.ambientDim + 1))))
      (p.restIncl_injective (M.incl_injective (Subtype.ext (congrArg (fun z => Fin.tail z) h :))))
  have hjPL : IsPL j := isPL_cons ((p.rest.isPL_cylinderHeight J).comp hρ)
    ((M.isPL_incl.comp p.isPL_restIncl).comp ((p.rest.isPL_cylinderProj J).comp hρ)) hj
  have hji : Function.Injective j := fun q q' hq =>
    hρi (hext ((hj q).symm.trans ((congrArg Subtype.val hq).trans (hj q'))))
  have htr (x) : (p.collarRest J hm x).1 = Fin.cons (p.rest.cylinderHeight J (t x)).1
      (M.incl (p.restIncl (p.rest.cylinderProj J (t x)))).1 := by
    rw [htm, ht.proj]
    rfl
  have hjr : range j = range (p.collarRest J hm) ∪
      range (p.collarCylinder J hm ∘ Y.cylinderSide J) := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨q, rfl⟩
      obtain ⟨h0, -⟩ | ⟨-, y, hy⟩ := (j q).2
      · have h0 : m = (p.rest.cylinderHeight J (ρ q)).1 :=
          h0.symm.trans (congrFun (hj q) (0 : Fin (M.ambientDim + 1)))
        exact .inl ⟨p.rest.cylinderProj J (ρ q), Subtype.ext ((congrArg (fun t : ℝ =>
          (Fin.cons t (M.incl _).1 : Fin (M.ambientDim + 1) → ℝ)) h0).trans (hj q).symm)⟩
      · rw [hj q] at hy
        obtain ⟨z, hz, rfl⟩ := (hιp _ _).1 (M.incl_injective (Subtype.ext hy)).symm
        refine .inr ⟨Y.bdry.slice (p.rest.cylinderHeight J (ρ q)) z, Subtype.ext ?_⟩
        rw [hj q, hz, hι]
        rfl
    · rintro _ ⟨x, rfl⟩
      obtain ⟨q, hq⟩ := hρr.superset (.inl ⟨x, rfl⟩)
      exact ⟨q, Subtype.ext ((hj q).trans (hq ▸ (htr x).symm))⟩
    · rintro _ ⟨q, rfl⟩
      obtain ⟨q', hq'⟩ := hρr.superset (.inr ⟨p.rest.bdry.slice (Y.bdry.cylinderHeight J q)
        ⟨(ι' (Y.bdry.cylinderProj J q)).1, _, hιr _, rfl⟩, rfl⟩)
      refine ⟨q', Subtype.ext ((hj q').trans (hq' ▸ ?_))⟩
      exact congrArg (fun b => (Fin.cons (Y.bdry.cylinderHeight J q).1 (M.incl b).1 :
        Fin (M.ambientDim + 1) → ℝ)) (hι (Y.bdry.cylinderProj J q))
  obtain ⟨u', β', σ', hβ, hσ, hu', ⟨z', hz', huz'⟩, hw'⟩ := h.exists_restrictsBd hjPL hji hjr hw
  suffices u' = u from this ▸ hw'.restricts
  have hcover (q) : q ∈ range β' ∨ q ∈ range σ' := by
    obtain ⟨x, hx⟩ | ⟨t, ht⟩ := hjr.subset ⟨q, rfl⟩
    exacts [.inl ⟨x, hji ((congrFun hβ x).trans hx)⟩, .inr ⟨t, hji ((congrFun hσ t).trans ht)⟩]
  have hβu : S.Restricts β' u r := by
    refine S.restricts_of_comp (isPL_of_comp_injective hjPL hji (hβ ▸ p.isPL_collarRest J hm)) hu
      ((funext fun x => ?_ : t = ρ ∘ β') ▸ ?_)
    · exact hext ((htr x).symm.trans
        ((congrArg Subtype.val (congrFun hβ x)).symm.trans (hj (β' x))))
    · exact S.restricts_of_comp ht.isPL hz
        ((funext ht.proj : p.rest.cylinderProj J ∘ t = id) ▸ S.restricts_id r)
  have hσu : S.Restricts σ' u z' := by
    have hrd : S.Restricts ι' r d := by
      obtain ⟨hr, -, hs⟩ := (bd_mem_iff h.isPL_left h.isPL_right h.isPL_side
        fun q => (h.mem_iff q).2).1 hw
      exact restricts_end h.isEnd_fst h.isPL_corner hr hs
        (funext fun y => (h.left_eq_side_iff _ _).2 ⟨y, rfl, rfl⟩)
    have hσ' : IsPL σ' := isPL_of_comp_injective hjPL hji
      (hσ ▸ (p.isPL_collarCylinder J hm).comp (Y.isPL_cylinderSide J))
    refine S.restricts_of_comp hσ' hu (S.restricts_of_comp (hρ.comp hσ') hz
      ((funext fun q => ?_ : ι' ∘ Y.bdry.cylinderProj J = p.rest.cylinderProj J ∘ ρ ∘ σ') ▸
        S.restricts_comp hrd hz'))
    have := (congrArg Subtype.val (congrFun hσ q)).symm.trans (hj (σ' q))
    exact p.restIncl_injective ((hι _).trans (M.incl_injective (Subtype.ext
      (congrArg (fun q => Fin.tail q) this))))
  cases k with
  | zero =>
    refine S.eq_of_restricts_surjective (fun q => (hcover q).resolve_right ?_) hu' hβu
    rintro ⟨t, -⟩
    exact t.2.2.elim fun _ h => h.1
  | succ k => exact eq_of_restricts₂ hcover hu' huz' hβu hσu

end Collar

end SystemOfFields

end PLBlob
