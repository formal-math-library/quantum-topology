import Canon.Lemmas.InfinityCat.CoreflectionSections
import Canon.Lemmas.InfinityCat.CommaFinal
import Canon.Lemmas.InfinityCat.CylinderExtension
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.SectionColimit

/-!
# Coreflections in the fibres of a coCartesian fibration

Let `p : X ⟶ S` be a coCartesian fibration over a quasicategory and `P` a set of vertices of `X`
that the coCartesian edges preserve.  An arrow of a fibre that is strongly final among the arrows
of the fibre from `P` to its target is strongly final among all arrows of `X` from `P` to it
(compare Lurie, *Higher topos theory*, Proposition 4.3.1.10, for the dual).

## Main definitions and results

* `InfinityCat.overObjects.ofFibre`: the arrows of a fibre as arrows of the total space.
* `InfinityCat.IsCoCartesianFibration.isStronglyFinal_ofFibre`: the criterion.
* `InfinityCat.IsFibreCoreflection`: coreflections in the fibres.
* `InfinityCat.IsCoCartesianFibration.exists_coreflection_extension`: homotopies onto them extend.
* `InfinityCat.IsCoCartesianFibration.exists_fibrewise_coreflection`: so fibrewise coreflections
  of the values of a diagram extend to a coreflection of the diagram in the fibres.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S : SSet.{u}} (p : X ⟶ S) (P : Set (X _⦋0⦌)) {s : S _⦋0⦌}

/-- The vertices of a fibre that lie in `P`. -/
abbrev fibreMembers (s : S _⦋0⦌) : Set ((fibre p s : SSet.{u}) _⦋0⦌) := {v | v.1 ∈ P}

/-- The vertices of `P` in a fibre, as vertices of `P`. -/
noncomputable def fibreMembersIncl (s : S _⦋0⦌) :
    (fullSubcomplex (fibre p s : SSet.{u}) (fibreMembers p P s) : SSet.{u}) ⟶
      (fullSubcomplex X P : SSet.{u}) :=
  Subcomplex.lift ((fullSubcomplex _ _).ι ≫ (fibre p s).ι)
    (range_le_fullSubcomplex _ fun v =>
      ((vertex_mem_fullSubcomplex_iff _).1 v.2 : v.1 ∈ fibreMembers p P s))

/-- The faces of the edge of a map out of the interval are its values at the ends. -/
theorem δ_yonedaEquiv_eq_app (w : Δ[1] ⟶ X) (i : Fin 2) :
    X.δ i (SSet.yonedaEquiv w) = w.app _ (stdSimplex.obj₀Equiv.symm (i.rev)) := by
  rw [show SSet.yonedaEquiv w = w.app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp], ← δ_naturality_apply]
  refine congrArg (w.app _) (stdSimplex.ext _ _ fun l => ?_)
  fin_cases i <;> fin_cases l <;> rfl

/-- The edge of a homotopy at a vertex, as a value of the homotopy. -/
theorem yonedaEquiv_lift_const_comp {B : SSet.{u}} (k : B _⦋0⦌) (G : Δ[1] ⊗ B ⟶ X) :
    SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ G) =
      G.app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
        B.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op k) := by
  rw [SSet.yonedaEquiv_comp]
  rfl

/-- The edge of a homotopy at a vertex where it is fixed is invertible. -/
theorem nonempty_invStruct_of_fixed {n : ℕ} {A : (Δ[n + 1] : SSet.{u}).Subcomplex}
    {A' : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).Subcomplex} {R : (A : SSet.{u}) ⊗ Δ[1] ⟶ X}
    {G : Δ[1] ⊗ (A' : SSet.{u}) ⟶ X} {k : (A' : SSet.{u}) _⦋0⦌}
    (hG : ∀ (z : (A' : SSet.{u}).obj (op ⦋1⦌)) (h : z.1.1 ∈ A.obj _),
      (∀ l, stdSimplex.asOrderHom z.1.1 l = stdSimplex.asOrderHom k.1.1 0) →
        G.app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), z) =
          R.app (op ⦋1⦌) (⟨z.1.1, h⟩, z.1.2))
    (hk : k.1.1 ∈ A.obj _) :
    Nonempty (Edge.mk' (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ G))).InvStruct := by
  let w : ((A : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋0⦌ := (⟨k.1.1, hk⟩, k.1.2)
  let c := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  have key : SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ G) = X.σ 0 (R.app _ w) := by
    rw [yonedaEquiv_lift_const_comp]
    refine (hG ((A' : SSet.{u}).map c k) (A.map c hk) fun l => rfl).trans ?_
    refine (NatTrans.naturality_apply R c w).trans ?_
    exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => X.map f.op _) (Subsingleton.elim _ _)
  refine ⟨(Edge.InvStruct.invStructId (R.app _ w)).ofEq ?_⟩
  rw [Edge.id_edge]
  exact key.symm

namespace overObjects

/-- The arrows of a fibre from `P` to `x`, as arrows of the total space. -/
noncomputable def ofFibre (x : (fibre p s : SSet.{u}) _⦋0⦌) :
    overObjects (fullSubcomplex (fibre p s : SSet.{u}) (fibreMembers p P s)).ι x ⟶
      overObjects (fullSubcomplex X P).ι x.1 :=
  mk (base _ _ ≫ fibreMembersIncl p P s) (homotopy (𝟙 _) ≫ (fibre p s).ι)
    (by
      rw [← Category.assoc ι₀, ι₀_homotopy, fibreMembersIncl]
      simp only [Category.assoc, Category.id_comp, Subcomplex.lift_ι])
    (by rw [← Category.assoc, ι₁_homotopy, const_comp]; rfl)

end overObjects

variable {p P}

open overObjects in
/-- An arrow of a fibre that is strongly final among those from `P` to its target is so in the
total space, when coCartesian edges preserve `P`. -/
theorem IsCoCartesianFibration.isStronglyFinal_ofFibre [Quasicategory X] [Quasicategory S]
    (hp : IsCoCartesianFibration p)
    (hP : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → X.δ 1 e ∈ P → X.δ 0 e ∈ P)
    {x : (fibre p s : SSet.{u}) _⦋0⦌}
    {e : (overObjects (fullSubcomplex (fibre p s : SSet.{u}) (fibreMembers p P s)).ι x) _⦋0⦌}
    (he : IsStronglyFinal e) : IsStronglyFinal ((ofFibre p P x).app _ e) := by
  intro n σ hσ
  have := hp.1
  let L : Fin (n + 2) := Fin.last (n + 1)
  let pm : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n L
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let g : (A : SSet.{u}) ⟶ (fullSubcomplex X P : SSet.{u}) := σ ≫ base _ _
  let R : (A : SSet.{u}) ⊗ Δ[1] ⟶ X := homotopy σ
  have hR₀ : ι₀ ≫ R = g ≫ (fullSubcomplex X P).ι := overObjects.ι₀_homotopy σ
  have hR₁ : ∀ d a, R.app d (a, endSimplex d 1) = X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x.1 :=
    fun d a => congrArg (fun φ : (A : SSet.{u}) ⟶ X => φ.app d a) (overObjects.ι₁_homotopy σ)
  have hxs : ∀ d : SimplexCategoryᵒᵖ, p.app d (X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x.1) =
      S.map (SimplexCategory.const d.unop ⦋0⦌ 0).op s := fun d =>
    (NatTrans.naturality_apply p _ _).trans (congrArg _
      ((congrArg (fun φ : (fibre p s : SSet.{u}) ⟶ S => φ.app _ x) (fibre_ι_comp p s)).trans
        (by
          change S.map (SimplexCategory.const _ ⦋0⦌ 0).op s = s
          rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
            Functor.map_id_apply])))
  -- the last vertex is an arrow of the fibre
  let ε : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ (fibre p s : SSet.{u}) :=
    homotopy (SSet.yonedaEquiv.symm e)
  have hpm : SSet.yonedaEquiv.symm pm ≫ σ = SSet.yonedaEquiv.symm e ≫ ofFibre p P x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact hσ
  have hRpm : SSet.yonedaEquiv.symm pm ▷ Δ[1] ≫ R = ε ≫ (fibre p s).ι := by
    rw [← overObjects.homotopy_comp, hpm, overObjects.homotopy_comp, ofFibre,
      overObjects.homotopy_mk, ← Category.assoc, ← overObjects.homotopy_comp, Category.comp_id]
  let V : (A : SSet.{u}).Subcomplex := (stdSimplex.face {L}).preimage A.ι
  have hV : ∀ (k : SimplexCategoryᵒᵖ) (a : (A : SSet.{u}).obj k), a ∈ V.obj k →
      ∀ t, R.app k (a, t) =
        (ε.app k ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : (A : SSet.{u}) ⟶ Δ[0]).app k a, t)).1 := by
    rintro ⟨⟨q⟩⟩ a ha t
    refine Eq.trans ?_ (congrArg (fun φ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X => φ.app (op ⦋q⦌)
      ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : (A : SSet.{u}) ⟶ Δ[0]).app _ a, t)) hRpm)
    refine congrArg (fun b => R.app _ (b, t)) ?_
    exact Subtype.ext (stdSimplex.ext _ _ fun l =>
      Finset.mem_singleton.1 ((stdSimplex.mem_face_iff _ a.1).1 ha l))
  have hεp : ∀ (k : SimplexCategoryᵒᵖ) b, p.app k (ε.app k b).1 =
      S.map (SimplexCategory.const k.unop ⦋0⦌ 0).op s := fun k b =>
    congrArg (fun φ : (fibre p s : SSet.{u}) ⟶ S => φ.app k (ε.app k b)) (fibre_ι_comp p s)
  have hVL : ∀ {q : ℕ} (y : (Δ[n + 1] : SSet.{u}) _⦋q⦌) (hy : y ∈ A.obj _),
      (∀ l, stdSimplex.asOrderHom y l = L) → (⟨y, hy⟩ : (A : SSet.{u}) _⦋q⦌) ∈ V.obj _ :=
    fun {q} y hy h => (stdSimplex.mem_face_iff _ y).2 fun l => Finset.mem_singleton.2 (h l)
  have hA : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    simp [A, boundary_obj_eq_univ]
  have hlast : ∀ {m : ℕ} {y : (Δ[n + 1] : SSet.{u}) _⦋m⦌}, y ∉ A.obj _ →
      stdSimplex.asOrderHom y (Fin.last m) = L := fun {m y} hy => by
    have hs : Function.Surjective (stdSimplex.asOrderHom y) := by
      by_contra h
      exact hy h
    obtain ⟨i, hi⟩ := hs L
    exact le_antisymm (Fin.le_last _)
      (hi.ge.trans ((stdSimplex.asOrderHom y).monotone (Fin.le_last i)))
  -- the filler in the base
  obtain ⟨v, hvA, hv₁⟩ := exists_cylinder_extension A hA (R ≫ p) (SSet.const s)
    (by ext d a; exact (congrArg (p.app d) (hR₁ d a)).trans (hxs d))
    fun m b _ hb => by
      refine ⟨(Edge.InvStruct.invStructId s).ofEq ?_⟩
      rw [Edge.id_edge]
      refine Eq.symm ((congrArg (p.app (op ⦋1⦌)) (hV _ _
        (hVL _ _ fun _ => hlast hb) _)).trans ((hεp _ _).trans ?_))
      exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => S.map f.op s) (Subsingleton.elim _ _)
  have hv₁' : ∀ d (q : (Δ[n + 1] : SSet.{u}).obj d), v.app d (q, endSimplex d 1) =
      S.map (SimplexCategory.const d.unop ⦋0⦌ 0).op s := fun d q =>
    congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ S => φ.app d q) hv₁
  have hvA' : ∀ d (a : (A : SSet.{u}).obj d) r, v.app d (a.1, r) = p.app d (R.app d (a, r)) :=
    fun d a r => congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ S => φ.app d (a, r)) hvA
  -- pushed to the fibre, with the end and the last vertex fixed
  let top : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] :=
    mapOfPair ⟨fun w => max w.1 w.2, fun a b h => max_le_max h.1 h.2⟩
  let M : Δ[1] ⊗ (Δ[n + 1] ⊗ Δ[1]) ⟶ S :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ top) ≫ v
  have hM₁ : ∀ d q r, M.app d (endSimplex d 1, (q, r)) =
      S.map (SimplexCategory.const d.unop ⦋0⦌ 0).op s := fun d q r =>
    (congrArg (fun w => v.app d (q, w)) (stdSimplex.ext _ _ fun l =>
      max_eq_left (Fin.le_last _))).trans (hv₁' d q)
  have hM₀ : ∀ d q r, M.app d (endSimplex d 0, (q, r)) = v.app d (q, r) := fun d q r =>
    congrArg (fun w => v.app d (q, w)) (stdSimplex.ext _ _ fun l => max_eq_right (Fin.zero_le _))
  have htop : ∀ d t, top.app d (t, endSimplex d 1) = endSimplex d 1 := fun d t =>
    stdSimplex.ext _ _ fun l => max_eq_right (Fin.le_last _)
  let fixedPart : ((A : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
    V.preimage (fst _ _) ⊔ (stdSimplex.face {1}).preimage (snd _ _)
  have hend : ∀ (d : SimplexCategoryᵒᵖ) (r : (Δ[1] : SSet.{u}).obj d),
      r ∈ (stdSimplex.face {1} : (Δ[1] : SSet.{u}).Subcomplex).obj d → r = endSimplex d 1 := by
    rintro ⟨⟨q⟩⟩ r hr
    exact stdSimplex.ext _ _ fun l => Finset.mem_singleton.1 ((stdSimplex.mem_face_iff _ r).1 hr l)
  obtain ⟨Φ, hΦp, hΦfix, hΦ₀, hΦe⟩ := hp.exists_transport_of_mono fixedPart.ι R
    (Δ[1] ◁ (A.ι ▷ Δ[1]) ≫ M) (snd _ _ ≫ fixedPart.ι ≫ R)
    (by ext d ⟨a, r⟩; exact (hM₀ d a.1 r).trans (hvA' d a r))
    (by
      ext d ⟨t, ⟨⟨a, r⟩, h⟩⟩
      refine Eq.trans ?_ (hvA' d a (top.app d (t, r))).symm
      change p.app d (R.app d (a, r)) = _
      rcases h with h | h
      · exact (congrArg (p.app d) (hV d a h _)).trans
          ((hεp _ _).trans ((congrArg (p.app d) (hV d a h _)).trans (hεp _ _)).symm)
      · exact congrArg (fun w => p.app d (R.app d (a, w)))
          ((hend d r h).trans ((congrArg (fun w => top.app d (t, w)) (hend d r h)).trans (htop d t)).symm))
    (by rw [lift_snd_assoc, Category.id_comp])
    (fun k => by
      rw [lift_snd_assoc, const_comp]
      refine isCoCartesianEdge_of_invStruct p ⟨(Edge.InvStruct.invStructId ((fixedPart.ι ≫ R).app _ k)).ofEq ?_⟩
      rw [Edge.id_edge]
      exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => X.map r.op _) (Subsingleton.elim _ _))
  have hΦp' : ∀ d t (a : (A : SSet.{u}).obj d) r, p.app d (Φ.app d (t, (a, r))) =
      M.app d (t, (a.1, r)) := fun d t a r =>
    congrArg (fun φ : Δ[1] ⊗ ((A : SSet.{u}) ⊗ Δ[1]) ⟶ S => φ.app d (t, (a, r))) hΦp
  have hΦ₀' : ∀ d a r, Φ.app d (endSimplex d 0, (a, r)) = R.app d (a, r) := fun d a r =>
    congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ X => φ.app d (a, r)) hΦ₀
  have hΦfix' : ∀ d t a r, (a, r) ∈ fixedPart.obj d → Φ.app d (t, (a, r)) = R.app d (a, r) :=
    fun d t a r h =>
      congrArg (fun φ : Δ[1] ⊗ (fixedPart : SSet.{u}) ⟶ X => φ.app d (t, ⟨(a, r), h⟩)) hΦfix
  let one (T : SSet.{u}) : T ⟶ Δ[1] ⊗ T := lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 T)
  have hΦ₁ : (one _ ≫ Φ) ≫ p = SSet.const s := by
    ext d ⟨a, r⟩
    exact (hΦp' d _ a r).trans (hM₁ d a.1 r)
  let R' : (A : SSet.{u}) ⊗ Δ[1] ⟶ (fibre p s : SSet.{u}) :=
    Subcomplex.lift _ (range_le_fibre p s _ hΦ₁)
  let g' : (A : SSet.{u}) ⟶ (fullSubcomplex (fibre p s : SSet.{u}) (fibreMembers p P s) : SSet.{u}) :=
    Subcomplex.lift (ι₀ ≫ R') (range_le_fullSubcomplex _ fun a => by
      let w : Δ[1] ⟶ X := lift (𝟙 Δ[1]) (SSet.const ((a, stdSimplex.obj₀Equiv.symm 0) :
        ((A : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋0⦌)) ≫ Φ
      have hw : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌,
          w.app _ t = Φ.app _ (t, (a, stdSimplex.obj₀Equiv.symm 0)) := fun t =>
        congrArg (fun z => Φ.app (op ⦋0⦌) (t, z))
          ((congrArg (fun ψ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ =>
            (((A : SSet.{u}) ⊗ Δ[1] : SSet.{u})).map ψ.op _) (Subsingleton.elim _ (𝟙 _))).trans
              (((A : SSet.{u}) ⊗ Δ[1] : SSet.{u}).map_id_apply _ _))
      have h₁ : X.δ 1 (SSet.yonedaEquiv w) = R.app _ (a, stdSimplex.obj₀Equiv.symm 0) := by
        rw [δ_yonedaEquiv_eq_app]
        refine (hw _).trans (Eq.trans ?_ (hΦ₀' (op ⦋0⦌) a _))
        exact congrArg (fun t => Φ.app (op ⦋0⦌) (t, _))
          (stdSimplex.ext _ (endSimplex _ 0) fun l => rfl)
      have h₀ : R.app _ (a, stdSimplex.obj₀Equiv.symm 0) ∈ P := by
        have := congrArg (fun φ : (A : SSet.{u}) ⟶ X => φ.app (op ⦋0⦌) a) hR₀
        exact this ▸ (vertex_mem_fullSubcomplex_iff _).1 (g.app _ a).2
      have := hP _ (hΦe (a, stdSimplex.obj₀Equiv.symm 0)) (by rw [h₁]; exact h₀)
      rw [δ_yonedaEquiv_eq_app] at this
      have e : ((ι₀ ≫ R').app (op ⦋0⦌) a).1 =
          w.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.rev 0)) :=
        (congrArg (Φ.app (op ⦋0⦌)) (Prod.ext (stdSimplex.ext _ _ fun l => rfl)
          (Prod.ext rfl (stdSimplex.ext _ _ fun l => rfl)))).trans (hw _).symm
      change ((ι₀ ≫ R').app (op ⦋0⦌) a).1 ∈ P
      rw [e]
      exact this)
  obtain ⟨ρ, hρ⟩ := he n (overObjects.mk g' R' (Subcomplex.lift_ι _ _).symm (by
      ext d a
      exact Subtype.ext ((hΦfix' d _ a _ (Or.inr (by
        obtain ⟨⟨q⟩⟩ := d
        exact (stdSimplex.mem_face_iff _ _).2 fun _ => Finset.mem_singleton.2 rfl))).trans
          (hR₁ d a)))) (by
    rw [← SSet.yonedaEquiv.symm.injective.eq_iff]
    rw [show SSet.yonedaEquiv.symm (((overObjects.mk g' R' _ _)).app _ pm) =
      SSet.yonedaEquiv.symm pm ≫ overObjects.mk g' R' _ _ from SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])]
    have hh : SSet.yonedaEquiv.symm pm ▷ Δ[1] ≫ R' = ε := by
      rw [← cancel_mono (fibre p s).ι, Category.assoc, Subcomplex.lift_ι, ← hRpm]
      ext ⟨⟨q⟩⟩ ⟨z, t⟩
      exact hΦfix' _ _ _ _ (Or.inl (hVL _ _ fun _ => rfl))
    refine overObjects.hom_ext ?_ ?_
    · rw [Category.assoc, overObjects.mk_base,
        ← cancel_mono (fullSubcomplex (fibre p s : SSet.{u}) _).ι, Category.assoc,
        Subcomplex.lift_ι, ← overObjects.ι₀_homotopy, ← ι₀_comp_assoc, hh]
    · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, hh])
  let R'' : Δ[n + 1] ⊗ Δ[1] ⟶ (fibre p s : SSet.{u}) := overObjects.homotopy ρ
  have hR''A : (A.ι ▷ Δ[1]) ≫ R'' = R' := by
    rw [← overObjects.homotopy_comp, hρ, overObjects.homotopy_mk]
  -- pulled back
  let A' : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    A.preimage (fst _ _) ⊔ (stdSimplex.face {1}).preimage (snd _ _)
  let P₁ : (Δ[1] ⊗ (Δ[n + 1] ⊗ Δ[1]) : SSet.{u}).Subcomplex :=
    A.preimage (snd _ _ ≫ fst _ _)
  let P₂ : (Δ[1] ⊗ (Δ[n + 1] ⊗ Δ[1]) : SSet.{u}).Subcomplex :=
    (stdSimplex.face {1}).preimage (snd _ _ ≫ snd _ _)
  obtain ⟨G, hG₁, hG₂⟩ := exists_glue P₁ P₂ (P₁ ⊔ P₂) le_rfl
    (lift (P₁.ι ≫ fst _ _) (lift (Subcomplex.lift (P₁.ι ≫ snd _ _ ≫ fst _ _) (by
        rintro k _ ⟨w, rfl⟩
        exact w.2)) (P₁.ι ≫ snd _ _ ≫ snd _ _)) ≫ Φ)
    (SSet.const x.1)
    (by
      rintro d ⟨t, ⟨q, r⟩⟩ h₁ h₂
      refine (hΦfix' d t ⟨q, h₁⟩ r (Or.inr h₂)).trans ?_
      exact (congrArg (fun w => R.app d (⟨q, h₁⟩, w)) (hend d r h₂)).trans (hR₁ d _))
  let G' : Δ[1] ⊗ (A' : SSet.{u}) ⟶ X := Subcomplex.lift (Δ[1] ◁ A'.ι) (by
    rintro k _ ⟨⟨t, ⟨b, hb⟩⟩, rfl⟩
    exact hb) ≫ G
  have hG'₁ : ∀ d t q r (h : q ∈ A.obj d), G'.app d (t, ⟨(q, r), Or.inl h⟩) =
      Φ.app d (t, (⟨q, h⟩, r)) := fun d t q r h => hG₁ d (t, (q, r)) (Or.inl h) h
  have hG'₂ : ∀ d t q r (h : r ∈ (stdSimplex.face {1} : (Δ[1] : SSet.{u}).Subcomplex).obj d),
      G'.app d (t, ⟨(q, r), Or.inr h⟩) = X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x.1 :=
    fun d t q r h => hG₂ d (t, (q, r)) (Or.inr h) h
  obtain ⟨Ψ, hΨ, -, -⟩ := exists_lift_homotopy_one (p := p) A' (fun b => Or.inl (hA b.1)) G'
    (R'' ≫ (fibre p s).ι) M
    (by
      ext d ⟨⟨q, r⟩, h⟩
      rcases h with h | h
      · exact (hG'₁ d _ q r h).trans (congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶
          (fibre p s : SSet.{u}) => (φ.app d (⟨q, h⟩, r)).1) hR''A).symm
      · refine (hG'₂ d _ q r h).trans ((congrArg (fun w => (R''.app d (q, w)).1) (hend d r h)).trans
          (congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ (fibre p s : SSet.{u}) => (φ.app d q).1)
            (overObjects.ι₁_homotopy ρ))).symm)
    (by
      ext d ⟨t, ⟨⟨q, r⟩, h⟩⟩
      rcases h with h | h
      · exact (congrArg (p.app d) (hG'₁ d t q r h)).trans (hΦp' d t ⟨q, h⟩ r)
      · refine (congrArg (p.app d) (hG'₂ d t q r h)).trans ((hxs d).trans ?_)
        exact ((congrArg (fun w => v.app d (q, w)) ((congrArg (fun w => top.app d (t, w))
          (hend d r h)).trans (htop d t))).trans (hv₁' d q)).symm)
    (by
      ext d ⟨q, r⟩
      exact (congrArg (fun φ : (fibre p s : SSet.{u}) ⟶ S => φ.app d (R''.app d (q, r)))
        (fibre_ι_comp p s)).trans (hM₁ d q r).symm)
    fun m b _ hb => by
      have hb' : b.1 ∉ A.obj _ := fun h => hb (Or.inl h)
      refine nonempty_invStruct_of_fixed (R := R) (G := G') ?_
        (hA ((Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b.1))
      intro z h hl
      exact (hG'₁ _ _ z.1.1 z.1.2 h).trans
        (hΦfix' _ _ _ _ (Or.inl (hVL _ h fun l => (hl l).trans (hlast (y := b.1) hb'))))
  let H₀ : Δ[n + 1] ⊗ Δ[1] ⟶ X :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ Ψ
  have hH₀A : ∀ d q r (h : q ∈ A.obj d), H₀.app d (q, r) = R.app d (⟨q, h⟩, r) := fun d q r h =>
    (congrArg (fun φ : Δ[1] ⊗ (A' : SSet.{u}) ⟶ X => φ.app d (endSimplex d 0, ⟨(q, r), Or.inl h⟩))
      hΨ).trans ((hG'₁ d _ q r h).trans (hΦ₀' d ⟨q, h⟩ r))
  let g₀ : Δ[n + 1] ⟶ (fullSubcomplex X P : SSet.{u}) :=
    Subcomplex.lift (ι₀ ≫ H₀) (range_le_fullSubcomplex _ fun q => by
      change H₀.app (op ⦋0⦌) (q, endSimplex (op ⦋0⦌) 0) ∈ P
      rw [hH₀A _ q _ (hA q)]
      have := congrArg (fun φ : (A : SSet.{u}) ⟶ X => φ.app (op ⦋0⦌) ⟨q, hA q⟩) hR₀
      exact this ▸ (vertex_mem_fullSubcomplex_iff _).1 (g.app _ ⟨q, hA q⟩).2)
  refine ⟨overObjects.mk g₀ H₀ (Subcomplex.lift_ι _ _).symm ?_, overObjects.hom_ext ?_ ?_⟩
  · ext d q
    have h₁ : endSimplex.{u} d 1 ∈ (stdSimplex.face {1} : (Δ[1] : SSet.{u}).Subcomplex).obj d := by
      obtain ⟨⟨l⟩⟩ := d
      exact (stdSimplex.mem_face_iff _ _).2 fun _ => Finset.mem_singleton.2 rfl
    exact (congrArg (fun φ : Δ[1] ⊗ (A' : SSet.{u}) ⟶ X => φ.app d (endSimplex d 0,
      ⟨(q, endSimplex d 1), Or.inr h₁⟩)) hΨ).trans (hG'₂ d _ q _ h₁)
  · rw [Category.assoc, overObjects.mk_base, ← cancel_mono (fullSubcomplex X P).ι, Category.assoc,
      Subcomplex.lift_ι]
    refine Eq.trans ?_ hR₀
    ext d a
    exact hH₀A d a.1 _ a.2
  · rw [overObjects.homotopy_comp, overObjects.homotopy_mk]
    ext d ⟨a, r⟩
    exact hH₀A d a.1 r a.2

variable (p P) in
/-- An arrow of `X` is a coreflection in a fibre when it lies in a fibre and is strongly final
there among the arrows from `P` to its end. -/
def IsFibreCoreflection (η : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  ∃ (s : S _⦋0⦌) (y : (fibre p s : SSet.{u}) _⦋0⦌)
    (e : (overObjects (fullSubcomplex (fibre p s : SSet.{u}) (fibreMembers p P s)).ι y) _⦋0⦌),
    IsStronglyFinal e ∧ η = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
      overObjects.homotopy (SSet.yonedaEquiv.symm e) ≫ (fibre p s).ι

/-- An object over `x` whose arrow is a coreflection in a fibre is strongly final. -/
theorem IsCoCartesianFibration.isStronglyFinal_of_isFibreCoreflection [Quasicategory X]
    [Quasicategory S] (hp : IsCoCartesianFibration p)
    (hP : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → X.δ 1 e ∈ P → X.δ 0 e ∈ P) {x : X _⦋0⦌}
    (v : (overObjects (fullSubcomplex X P).ι x) _⦋0⦌)
    (hv : IsFibreCoreflection p P (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
      overObjects.homotopy (SSet.yonedaEquiv.symm v))) : IsStronglyFinal v := by
  obtain ⟨s, y, e, he, hη⟩ := hv
  obtain rfl : x = y.1 := by
    have h := congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ X => φ.app (op ⦋0⦌) (endSimplex (op ⦋0⦌) 1)) hη
    have hl := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ X =>
      φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) (overObjects.ι₁_homotopy (SSet.yonedaEquiv.symm v))
    have hr := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ (fibre p s : SSet.{u}) =>
      (φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).1)
      (overObjects.ι₁_homotopy (SSet.yonedaEquiv.symm e))
    have hid : ∀ (W : SSet.{u}) (w : W _⦋0⦌), (SSet.const w : (Δ[0] : SSet.{u}) ⟶ W).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = w := fun W w =>
      (congrArg (fun ψ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ => W.map ψ.op w)
        (Subsingleton.elim _ (𝟙 _))).trans (W.map_id_apply _ _)
    exact ((hid X x).symm.trans hl.symm).trans (h.trans (hr.trans (congrArg Subtype.val (hid _ y))))
  have hsnd : ∀ W : SSet.{u}, ∀ R : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ W,
      R = snd _ _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ R := fun W R => by
    ext d ⟨z, t⟩
    exact congrArg (fun w => R.app d (w, t)) (stdSimplex.ext _ _ fun l => Fin.ext (by omega))
  let f := SSet.yonedaEquiv.symm ((overObjects.ofFibre p P y).app _ e)
  have hf : overObjects.homotopy f =
      overObjects.homotopy (SSet.yonedaEquiv.symm e) ≫ (fibre p s).ι := by
    have h : f = SSet.yonedaEquiv.symm e ≫ overObjects.ofFibre p P y :=
      SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    rw [h, overObjects.homotopy_comp, overObjects.ofFibre, overObjects.homotopy_mk,
      ← Category.assoc, ← overObjects.homotopy_comp, Category.comp_id]
  have hR : overObjects.homotopy (SSet.yonedaEquiv.symm v) = overObjects.homotopy f := by
    rw [hsnd X (overObjects.homotopy _), hη, ← hf, ← hsnd X (overObjects.homotopy f)]
  have h : SSet.yonedaEquiv.symm v = f := by
    refine overObjects.hom_ext ?_ hR
    rw [← cancel_mono (fullSubcomplex X P).ι, ← overObjects.ι₀_homotopy, hR,
      overObjects.ι₀_homotopy]
  rw [SSet.yonedaEquiv.symm.injective h]
  exact hp.isStronglyFinal_ofFibre hP he

/-- An arrow out of `P` whose homotopy is a coreflection in a fibre is final over its target. -/
theorem IsCoCartesianFibration.isFinalOver_of_isFibreCoreflection [Quasicategory X]
    [Quasicategory S] (hp : IsCoCartesianFibration p)
    (hP : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → X.δ 1 e ∈ P → X.δ 0 e ∈ P)
    (m : (arrowsFrom (fullSubcomplex X P).ι) _⦋0⦌)
    (hm : IsFibreCoreflection p P (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
      arrowsFrom.homotopy (SSet.yonedaEquiv.symm m))) :
    IsFinalOver (arrowsFrom.π _) m := by
  refine arrowsFrom.isFinalOver_π _ (hp.isStronglyFinal_of_isFibreCoreflection hP _ ?_)
  rwa [overObjects.ofArrow, Equiv.symm_apply_apply, overObjects.homotopy_mk]

/-- The value at an end of the component of a homotopy at a vertex. -/
theorem app_endSimplex_of_component {B : SSet.{u}} (k : B _⦋0⦌) (h : B ⊗ Δ[1] ⟶ X) (i : Fin 2) :
    (lift (SSet.const k) (𝟙 Δ[1]) ≫ h).app (op ⦋0⦌) (endSimplex (op ⦋0⦌) i) =
      h.app (op ⦋0⦌) (k, endSimplex (op ⦋0⦌) i) :=
  congrArg (fun b => h.app (op ⦋0⦌) (b, endSimplex (op ⦋0⦌) i))
    ((congrArg (fun ψ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ => B.map ψ.op k)
      (Subsingleton.elim _ (𝟙 _))).trans (B.map_id_apply _ _))

/-- **Homotopies onto coreflections extend.**  Let `p` be a coCartesian fibration over a
quasicategory whose coCartesian edges preserve `P`.  A homotopy in the fibres from `P` to a
diagram, given on a simplicial subset with all the vertices, extends when its components at the
last vertices of the new simplices are coreflections in their fibres. -/
theorem IsCoCartesianFibration.exists_coreflection_extension [Quasicategory X] [Quasicategory S]
    (hp : IsCoCartesianFibration p)
    (hP : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → X.δ 1 e ∈ P → X.δ 0 e ∈ P)
    {B : SSet.{u}} (A : B.Subcomplex) (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (x : B ⟶ X)
    (h : (A : SSet.{u}) ⊗ Δ[1] ⟶ X) (hhp : h ≫ p = fst _ _ ≫ A.ι ≫ x ≫ p)
    (hh₁ : ι₁ ≫ h = A.ι ≫ x) (hh₀ : ∀ a : (A : SSet.{u}) _⦋0⦌, (ι₀ ≫ h).app _ a ∈ P)
    (hedge : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) →
      b ∉ A.obj (op ⦋n + 1⦌) → IsFibreCoreflection p P
        (lift (SSet.const (⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b,
          hA _⟩ : (A : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫ h)) :
    ∃ H : B ⊗ Δ[1] ⟶ X, (A.ι ▷ Δ[1]) ≫ H = h ∧ ι₁ ≫ H = x ∧
      H ≫ p = fst _ _ ≫ x ≫ p ∧ ∀ b : B _⦋0⦌, (ι₀ ≫ H).app _ b ∈ P := by
  let f : (A : SSet.{u}) ⟶ arrowsFrom (fullSubcomplex X P).ι :=
    arrowsFrom.mk (Subcomplex.lift (ι₀ ≫ h) (range_le_fullSubcomplex _ hh₀)) h
      (Subcomplex.lift_ι _ _).symm
  have hf : arrowsFrom.homotopy f = h := arrowsFrom.homotopy_mk _ _ _
  obtain ⟨s, hs, hsx⟩ := IsFinalOver.exists_extension (π := arrowsFrom.π _) A hA f x
    (by rw [← arrowsFrom.ι₁_homotopy, hf, hh₁])
    fun n b hb hbA => by
      refine hp.isFinalOver_of_isFibreCoreflection hP _ ?_
      convert hedge n b hb hbA using 1
      let w : (A : SSet.{u}) _⦋0⦌ :=
        ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b, hA _⟩
      have e : SSet.yonedaEquiv.symm (f.app _ w) = SSet.yonedaEquiv.symm w ≫ f :=
        SSet.yonedaEquiv.injective (by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
      rw [e, arrowsFrom.homotopy_comp, hf, lift_whiskerRight_assoc]
      ext d t
      exact congrArg (fun r => h.app d (r, t))
        (congrArg (fun ψ : d.unop ⟶ ⦋0⦌ => (A : SSet.{u}).map ψ.op w) (Subsingleton.elim _ _))
  obtain ⟨H, hHp, hH₁, hHA⟩ := hp.exists_homotopy_over x (arrowsFrom.homotopy s)
    (by rw [arrowsFrom.ι₁_homotopy, hsx]) A
    (by rw [← Category.assoc, ← arrowsFrom.homotopy_comp, hs, hf, hhp])
  have hHh : (A.ι ▷ Δ[1]) ≫ H = h := by rw [hHA, ← arrowsFrom.homotopy_comp, hs, hf]
  refine ⟨H, hHh, hH₁, hHp, fun b => ?_⟩
  rw [show (ι₀ ≫ H).app _ b = (ι₀ ≫ h).app _ ⟨b, hA b⟩ from
    congrArg (fun φ : (A : SSet.{u}) ⟶ X => φ.app _ ⟨b, hA b⟩)
      ((ι₀_comp_assoc A.ι H).symm.trans (congrArg (ι₀ ≫ ·) hHh))]
  exact hh₀ _

/-- A coreflection in a fibre starts in `P`. -/
theorem IsFibreCoreflection.start_mem {η : (Δ[1] : SSet.{u}) ⟶ X}
    (hη : IsFibreCoreflection p P η) : η.app (op ⦋0⦌) (endSimplex (op ⦋0⦌) 0) ∈ P := by
  obtain ⟨s, y, e, -, rfl⟩ := hη
  let g := SSet.yonedaEquiv.symm e ≫ overObjects.base _ _
  have hmem := (vertex_mem_fullSubcomplex_iff _).1
    (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).2
  have hb := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ (fibre p s : SSet.{u}) =>
    (φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).1)
    (overObjects.ι₀_homotopy (SSet.yonedaEquiv.symm e))
  refine (congrArg (· ∈ P) (Eq.trans ?_ hb)).mpr hmem
  rw [app_endSimplex_of_component]
  rfl

/-- A property of the value at a vertex holds of the value at its degeneracy in dimension zero. -/
theorem app_map_const_mem {Z : SSet.{u}} {Q : Set (X _⦋0⦌)} (φ : Z ⟶ X) (z : Z _⦋0⦌)
    (hz : φ.app _ z ∈ Q) :
    φ.app _ (Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z) ∈ Q := by
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Functor.map_id_apply]
  exact hz

/-- The component at a vertex of the homotopy of a map to the arrows is the arrow there. -/
theorem component_swap_uncurry {Z : SSet.{u}} (g : Z ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (z : Z _⦋0⦌) : lift (SSet.const z) (𝟙 Δ[1]) ≫ lift (snd _ _) (fst _ _) ≫
      MonoidalClosed.uncurry g = (homVertexEquiv (Δ[1] : SSet.{u}) X).symm (g.app _ z) := by
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, ← Category.assoc, comp_lift, lift_fst,
    lift_snd]

/-- Arrows given at the vertices are the components of a homotopy on the simplicial subset that
the vertices generate. -/
theorem exists_homotopy_vertexSubcomplex {K : SSet.{u}}
    (η : K _⦋0⦌ → ((Δ[1] : SSet.{u}) ⟶ X)) :
    ∃ h : (vertexSubcomplex K : SSet.{u}) ⊗ Δ[1] ⟶ X, ∀ k : K _⦋0⦌,
      lift (SSet.const (X := Δ[1]) (Y := (vertexSubcomplex K : SSet.{u}))
        ⟨k, mem_vertexSubcomplex k⟩) (𝟙 _) ≫ h = η k := by
  obtain ⟨g, hg⟩ := exists_hom_vertexSubcomplex (Z := (ihom (Δ[1] : SSet.{u})).obj X)
    fun k => homVertexEquiv _ X (η k)
  exact ⟨_, fun k => (component_swap_uncurry g _).trans
    ((congrArg _ (hg k)).trans (Equiv.symm_apply_apply _ _))⟩

/-- **Fibrewise coreflections extend to diagrams.**  Coreflections in the fibres of the values
of a diagram are the components of one homotopy in the fibres from a diagram in `P`. -/
theorem IsCoCartesianFibration.exists_fibrewise_coreflection [Quasicategory X] [Quasicategory S]
    (hp : IsCoCartesianFibration p)
    (hP : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → X.δ 1 e ∈ P → X.δ 0 e ∈ P)
    {K : SSet.{u}} (x : K ⟶ X) (η : K _⦋0⦌ → ((Δ[1] : SSet.{u}) ⟶ X))
    (hη : ∀ k, IsFibreCoreflection p P (η k))
    (hη₁ : ∀ k, (η k).app _ (endSimplex (op ⦋0⦌) 1) = x.app _ k) :
    ∃ H : K ⊗ Δ[1] ⟶ X, ι₁ ≫ H = x ∧ H ≫ p = fst _ _ ≫ x ≫ p ∧
      (∀ k, (ι₀ ≫ H).app _ k ∈ P) ∧ ∀ k, lift (SSet.const k) (𝟙 Δ[1]) ≫ H = η k := by
  obtain ⟨h, hk⟩ := exists_homotopy_vertexSubcomplex η
  have hηp : ∀ k, η k ≫ p = SSet.const ((x ≫ p).app _ k) := fun k => by
    obtain ⟨s, y, e, -, hs⟩ := hη k
    have hc : η k ≫ p = SSet.const s := by
      rw [hs, Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const]
    have := congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ S => φ.app _ (endSimplex (op ⦋0⦌) 1)) hc
    rw [NatTrans.comp_app_apply, hη₁] at this
    rw [hc, NatTrans.comp_app_apply, this]
    exact congrArg SSet.const ((congrArg (fun ψ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ => S.map ψ.op s)
      (Subsingleton.elim _ (𝟙 _))).trans (S.map_id_apply _ _)).symm
  have hh₁ : ι₁ ≫ h = (vertexSubcomplex K).ι ≫ x := by
    ext d a
    obtain ⟨v, rfl⟩ := exists_eq_map_const a
    refine (NatTrans.naturality_apply (ι₁ ≫ h) _ _).trans
      ((congrArg _ ?_).trans (NatTrans.naturality_apply ((vertexSubcomplex K).ι ≫ x) _ _).symm)
    exact (app_endSimplex_of_component _ h 1).symm.trans
      ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ X => φ.app (op ⦋0⦌) (endSimplex _ 1)) (hk v)).trans
        (hη₁ v))
  obtain ⟨H, hHh, hH₁, hHp, hH₀⟩ := hp.exists_coreflection_extension hP (vertexSubcomplex K)
    mem_vertexSubcomplex x h (by
      ext d ⟨a, t⟩
      obtain ⟨v, rfl⟩ := exists_eq_map_const a
      refine (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ S => φ.app d t)
        ((congrArg (· ≫ p) (hk v)).trans (hηp v))).trans ?_
      exact (NatTrans.naturality_apply (x ≫ p) _ _).symm)
    hh₁ (fun a => by
      obtain ⟨v, rfl⟩ := exists_eq_map_const a
      have e : h.app (op ⦋0⦌) ((⟨v, mem_vertexSubcomplex v⟩ :
          (vertexSubcomplex K : SSet.{u}) _⦋0⦌), endSimplex (op ⦋0⦌) 0) ∈ P := by
        exact (congrArg (· ∈ P) ((app_endSimplex_of_component _ h 0).symm.trans
          (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ X => φ.app (op ⦋0⦌) (endSimplex _ 0))
            (hk v)))).mpr (hη v).start_mem
      exact app_map_const_mem (ι₀ ≫ h) _ e)
    fun n b _ _ => by rw [hk]; exact hη _
  refine ⟨H, hH₁, hHp, hH₀, fun k => ?_⟩
  rw [← hk k, ← hHh]
  ext d t
  rfl

end InfinityCat
