import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.RelativeColimit
import Canon.Lemmas.InfinityCat.SectionColimit

/-!
# Colimits of coCartesian edges are coCartesian

Let `p` be a coCartesian fibration over a quasicategory whose transports keep colimit
cocones.  An edge between colimit cocones in fibres over an edge of diagrams whose members are
all coCartesian has a coCartesian apex (the step used in Lurie, *Higher algebra*, Proposition
3.2.3.1, to see that a colimit of algebras is an algebra).

## Main results

* `InfinityCat.relativeCones.exists_isCoCartesianPath`: transports of cones exist;
  `InfinityCat.relativeCones.exists_isCoCartesianPath_of_lifts` only asks for lifts of one edge.
* `InfinityCat.relativeCones.isCoCartesianEdge_apex`: the apex edge is coCartesian;
  `InfinityCat.relativeCones.isCoCartesianEdge_apex_of_isInitialOver` compares it with a transport.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A horn at the vertex `0` extends to a triangle over a given one when its three vertices are
initial over the map. -/
theorem IsInitialOver.exists_triangle {Z W : SSet.{u}} {π : Z ⟶ W} (e h : Z _⦋1⦌)
    (hs : Z.δ 1 h = Z.δ 1 e) (t : W _⦋2⦌) (h₂ : W.δ 2 t = π.app _ e)
    (h₁ : W.δ 1 t = π.app _ h) (hi₀ : IsInitialOver π (Z.δ 1 e))
    (hi₁ : IsInitialOver π (Z.δ 0 e)) (hi₂ : IsInitialOver π (Z.δ 0 h)) :
    ∃ T : Z _⦋2⦌, Z.δ 2 T = e ∧ Z.δ 1 T = h ∧ π.app _ T = t := by
  obtain ⟨σ₀, h01, h02⟩ := exists_horn_two_zero e h hs
  have hA : ∀ b : (Δ[2] : SSet.{u}) _⦋0⦌, b ∈ (Λ[2, 0] : Subcomplex.{u} _).obj (op ⦋0⦌) :=
    fun b => by rw [SSet.horn_obj_zero]; trivial
  have hcomm : σ₀ ≫ π = Λ[2, 0].ι ≫ SSet.yonedaEquiv.symm t := by
    apply horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc, h01, horn.ι_ι_assoc, yonedaEquiv_symm_comp]
      change _ = stdSimplex.map _ ≫ _
      rw [yonedaEquiv_symm_naturality_left]
      exact congr_arg _ h₂.symm
    · rw [← Category.assoc, h02, horn.ι_ι_assoc, yonedaEquiv_symm_comp]
      change _ = stdSimplex.map _ ≫ _
      rw [yonedaEquiv_symm_naturality_left]
      exact congr_arg _ h₁.symm
  have hv : ∀ b, IsInitialOver π (σ₀.app _ ⟨b, hA b⟩) := fun b => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
    have he : ∀ (j : Fin 2),
        (horn₂₀.ι₀₁ : Δ[1] ⟶ _).app _ (stdSimplex.obj₀Equiv.symm j) =
          ⟨stdSimplex.obj₀Equiv.symm ((2 : Fin 3).succAbove j), hA _⟩ := fun j =>
      Subtype.ext (stdSimplex.ext _ _ fun _ => rfl)
    have hh : ∀ (j : Fin 2),
        (horn₂₀.ι₀₂ : Δ[1] ⟶ _).app _ (stdSimplex.obj₀Equiv.symm j) =
          ⟨stdSimplex.obj₀Equiv.symm ((1 : Fin 3).succAbove j), hA _⟩ := fun j =>
      Subtype.ext (stdSimplex.ext _ _ fun _ => rfl)
    fin_cases i
    · have h' := congrArg (fun φ : Δ[1] ⟶ Z => φ.app _ (stdSimplex.obj₀Equiv.symm 0)) h01
      exact ((congrArg (σ₀.app _) (he 0)).symm.trans
        (h'.trans (yonedaEquiv_symm_app_zero e))) ▸ hi₀
    · have h' := congrArg (fun φ : Δ[1] ⟶ Z => φ.app _ (stdSimplex.obj₀Equiv.symm 1)) h01
      exact ((congrArg (σ₀.app _) (he 1)).symm.trans
        (h'.trans (yonedaEquiv_symm_app_one e))) ▸ hi₁
    · have h' := congrArg (fun φ : Δ[1] ⟶ Z => φ.app _ (stdSimplex.obj₀Equiv.symm 1)) h02
      exact ((congrArg (σ₀.app _) (hh 1)).symm.trans
        (h'.trans (yonedaEquiv_symm_app_one h))) ▸ hi₂
  obtain ⟨F, hF, hFπ⟩ := IsInitialOver.exists_extension (Λ[2, 0] : Subcomplex.{u} _) hA σ₀
    (SSet.yonedaEquiv.symm t) hcomm fun _ _ _ _ => hv _
  refine ⟨SSet.yonedaEquiv F, ?_, ?_, ?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    rw [← h01, ← hF, horn.ι_ι_assoc]
    change SSet.yonedaEquiv.symm (Z.map _ _) = stdSimplex.map _ ≫ _
    rw [← yonedaEquiv_symm_naturality_left, Equiv.symm_apply_apply]
  · apply SSet.yonedaEquiv.symm.injective
    rw [← h02, ← hF, horn.ι_ι_assoc]
    change SSet.yonedaEquiv.symm (Z.map _ _) = stdSimplex.map _ ≫ _
    rw [← yonedaEquiv_symm_naturality_left, Equiv.symm_apply_apply]
  · rw [← SSet.yonedaEquiv_comp, hFπ, Equiv.apply_symm_apply]

namespace relativeCones

variable {X S L : SSet.{u}} {p : X ⟶ S}

/-- **Transports of cones exist** over a path of diagrams made of coCartesian edges, as soon as
the edge of the base below it has coCartesian lifts at every vertex over its source. -/
theorem exists_isCoCartesianPath_of_lifts [InnerFibration p] (d : Δ[1] ⟶ relativeDiagrams p L)
    (hlift : ∀ x : X _⦋0⦌, p.app _ x = (relativeDiagrams.base d).app _
      (stdSimplex.obj₀Equiv.symm 0) → ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ IsCoCartesianEdge p e ∧
        p.app _ e = SSet.yonedaEquiv (relativeDiagrams.base d))
    (z : (relativeCones p L) _⦋0⦌)
    (hzd : (toDiagrams p L).app _ z = d.app _ (stdSimplex.obj₀Equiv.symm 0))
    (hd : ∀ l : L _⦋0⦌, IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (const l) (𝟙 _) ≫ relativeDiagrams.diagram d))) :
    ∃ c : Δ[1] ⟶ relativeCones p L, c.app _ (stdSimplex.obj₀Equiv.symm 0) = z ∧
      c ≫ toDiagrams p L = d ∧ IsCoCartesianPath c := by
  have hcomp : ∀ {K : SSet.{u}} (k : K _⦋0⦌), SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫
      fst Δ[1] K ≫ relativeDiagrams.base d) = SSet.yonedaEquiv (relativeDiagrams.base d) :=
    fun k => by rw [lift_fst_assoc, Category.id_comp]
  have hv₀ : (const z : (Δ[0] : SSet.{u}) ⟶ relativeCones p L) ≫ toDiagrams p L =
      const (stdSimplex.obj₀Equiv.symm 0) ≫ d := by
    rw [const_comp, const_comp, hzd]
  have hz : apexAt z = (apex (const z : (Δ[0] : SSet.{u}) ⟶ relativeCones p L)).app _
      (stdSimplex.obj₀Equiv.symm 0) := by
    rw [apex, const_comp]
    exact ((congrArg (fun ψ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map ψ.op (apexAt z))
      (Subsingleton.elim _ (𝟙 _))).trans (by rw [op_id, Functor.map_id_apply])).symm
  obtain ⟨eT, heTp, -, heT₀, heTedge⟩ := exists_coCartesian_lift_homotopy_of_mono
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (apex (const z : (Δ[0] : SSet.{u}) ⟶ relativeCones p L))
    (fst Δ[1] Δ[0] ≫ relativeDiagrams.base d) (Δ[1] ◁ (⊥ : Subcomplex.{u} _).ι ≫ snd _ _ ≫
      apex (const z : (Δ[0] : SSet.{u}) ⟶ relativeCones p L))
    (by
      rw [lift_fst_assoc, ← base_comp_toDiagrams, hv₀]
      exact (Category.assoc _ _ _).symm)
    (by ext m ⟨r, q⟩; exact q.2.elim) (by ext m q; exact q.2.elim) (fun k => k.2.elim)
    (fun k _ => by
      rw [hcomp]
      refine hlift _ ?_
      have h := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ S => φ.app _ k)
        ((base_comp_toDiagrams _).symm.trans (congrArg relativeDiagrams.base hv₀))
      refine h.trans ?_
      rw [relativeDiagrams.base, Category.assoc, const_comp, const_app_vertex])
  let pt : Δ[1] ⊗ L ⟶ L ⊗ Δ[1] := lift (snd _ _) (fst _ _)
  let S₀ : L.Subcomplex := ⊥
  obtain ⟨g, hg₀, hg₁, -⟩ := exists_homotopyOnEnds S₀
    (Δ[1] ◁ (S₀.ι ▷ Δ[1]) ≫ snd _ _ ≫ coneAt z)
    (pt ≫ relativeDiagrams.diagram d) (Δ[1] ◁ const (stdSimplex.obj₀Equiv.symm 0) ≫ eT)
    (fun d _ b => b.2.elim) (fun d _ b => b.2.elim)
  have hcases : ∀ {m} (y : (cylinderRim S₀ : SSet.{u}).obj m),
      ∃ (b : L.obj m) (i : Fin 2),
          y = ⟨(b, endSimplex m i), end_mem_cylinderRim S₀ m b i⟩ := fun {m} y => by
    rcases (Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2 with h | h
    · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
      exact ⟨y.1.1, i, Subtype.ext (Prod.ext rfl hi)⟩
    · exact h.elim
  have hdp : ∀ m (r : (Δ[1] : SSet.{u}).obj m) l,
      p.app m ((relativeDiagrams.diagram d).app m (l, r)) = (relativeDiagrams.base d).app m r :=
    fun m r l => congrArg (fun φ : L ⊗ Δ[1] ⟶ S => φ.app m (l, r))
      (relativeDiagrams.diagram_comp d)
  have heTp' : ∀ m r q, p.app m (eT.app m (r, q)) = (relativeDiagrams.base d).app m r :=
    fun m r q => congrArg (fun φ : Δ[1] ⊗ Δ[0] ⟶ S => φ.app m (r, q)) heTp
  obtain ⟨GT, hGTp, hGTg, hGT₀, hGTedge⟩ := exists_coCartesian_lift_homotopy_of_mono
    (cylinderRim S₀).ι (coneAt z) (fst _ _ ≫ relativeDiagrams.base d) g (by
      ext m ⟨l, t⟩
      refine Eq.trans ?_ (congrArg (fun φ : (L ⊗ Δ[0]) ⊗ Δ[1] ⟶ S => φ.app m
        ((l, (const (stdSimplex.obj₀Equiv.symm 0) : L ⟶ Δ[0]).app m l), t))
          ((congrArg (fun w => cone w ≫ p) (Category.comp_id (const z :
            (Δ[0] : SSet.{u}) ⟶ relativeCones p L))).trans (cone_comp _))).symm
      exact congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ S =>
        φ.app m ((const (stdSimplex.obj₀Equiv.symm 0) : L ⟶ Δ[0]).app m l))
          ((congrArg relativeDiagrams.base hv₀).symm.trans (base_comp_toDiagrams _)))
    (by
      ext m ⟨r, y⟩
      obtain ⟨l, i, rfl⟩ := hcases y
      fin_cases i
      · exact (congrArg (p.app m) (hg₀ m r l)).trans (hdp m r l)
      · exact (congrArg (p.app m) (hg₁ m r l)).trans (heTp' m r _))
    (by
      ext m y
      obtain ⟨l, i, rfl⟩ := hcases y
      fin_cases i
      · refine (hg₀ m _ l).trans ?_
        exact congrArg (fun φ : L ⊗ Δ[0] ⟶ X =>
          φ.app m (l, (const (stdSimplex.obj₀Equiv.symm 0) : L ⟶ Δ[0]).app m l))
          ((relativeDiagrams.diagram_natural _ _).symm.trans
            ((congrArg relativeDiagrams.diagram hv₀).symm.trans (diagram_comp_toDiagrams _)))
      · refine (hg₁ m _ l).trans ?_
        refine (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ X => φ.app m
          ((const (stdSimplex.obj₀Equiv.symm 0) : L ⟶ Δ[0]).app m l)) heT₀).trans ?_
        exact (congrArg (fun φ : L ⊗ Δ[0] ⟶ X =>
          φ.app m (l, (const (stdSimplex.obj₀Equiv.symm 0) : L ⟶ Δ[0]).app m l))
          (ι₁_cone (const z : (Δ[0] : SSet.{u}) ⟶ relativeCones p L))).symm)
    (fun k => by
      obtain ⟨l, i, rfl⟩ := hcases k
      fin_cases i
      · convert hd l using 2
        ext m r
        exact Eq.trans (congrArg (fun w => g.app m (r, w))
          (Subtype.ext (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))))
            (hg₀ m r ((const l : (Δ[1] : SSet.{u}) ⟶ L).app m r))
      · convert heTedge (stdSimplex.obj₀Equiv.symm 0) using 2
        ext m r
        exact Eq.trans (congrArg (fun w => g.app m (r, w))
          (Subtype.ext (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))))
            (hg₁ m r ((const l : (Δ[1] : SSet.{u}) ⟶ L).app m r)))
    (fun k _ => by
      rw [hcomp]
      refine hlift _ ?_
      have h := congrArg (fun φ : (L ⊗ Δ[0]) ⊗ Δ[1] ⟶ S => φ.app _
        ((k.1, stdSimplex.obj₀Equiv.symm 0), k.2))
          (cone_comp (const z : (Δ[0] : SSet.{u}) ⟶ relativeCones p L))
      have hc : (coneAt z).app _ k = (cone (const z : (Δ[0] : SSet.{u}) ⟶ relativeCones p L)).app _
          ((k.1, stdSimplex.obj₀Equiv.symm 0), k.2) := by
        conv_lhs => rw [← const_app_vertex (X := (Δ[0] : SSet.{u})) z
          (stdSimplex.obj₀Equiv.symm 0), coneAt_app]
        exact congrArg (fun v => (cone (const z : (Δ[0] : SSet.{u}) ⟶ relativeCones p L)).app _
          ((k.1, v), k.2)) (stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
      refine ((congrArg (p.app _) hc).trans h).trans ?_
      exact congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ S =>
        φ.app _ (stdSimplex.obj₀Equiv.symm 0))
          ((congrArg relativeDiagrams.base hv₀).symm.trans (base_comp_toDiagrams _)).symm)
  have hGTg' : ∀ m r (y : (cylinderRim S₀ : SSet.{u}).obj m), GT.app m (r, y.1) = g.app m (r, y) :=
    fun m r y => congrArg (fun φ : Δ[1] ⊗ (cylinderRim S₀ : SSet.{u}) ⟶ X => φ.app m (r, y)) hGTg
  obtain ⟨c, hcone, hapex⟩ := exists_hom (p := p) (L := L) (T := Δ[1])
    (lift (fst _ _ ≫ snd _ _) (fst _ _ ▷ Δ[1]) ≫ GT)
    (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ eT) (by
      ext m ⟨l, r⟩
      exact (hGTg' m r ⟨_, end_mem_cylinderRim S₀ m l 1⟩).trans (hg₁ m r l))
    (by
      ext m ⟨⟨l, r⟩, t⟩
      exact (congrArg (fun φ : Δ[1] ⊗ (L ⊗ Δ[1]) ⟶ S => φ.app m (r, (l, t))) hGTp).trans
        (heTp' m r _).symm)
  refine ⟨c, vertex_ext ?_ ?_, relativeDiagrams.hom_ext ?_ ?_, ?_, fun y => ?_⟩
  · rw [coneAt_app, hcone]
    ext m ⟨l, t⟩
    exact congrArg (fun φ : L ⊗ Δ[1] ⟶ X => φ.app m (l, t)) hGT₀
  · refine (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ X =>
      φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hapex).trans ?_
    rw [hz]
    exact congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ X =>
      φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) heT₀
  · rw [diagram_comp_toDiagrams, hcone]
    ext m ⟨l, r⟩
    exact (hGTg' m r ⟨_, end_mem_cylinderRim S₀ m l 0⟩).trans (hg₀ m r l)
  · rw [base_comp_toDiagrams, hapex]
    ext m r
    exact heTp' m r _
  · rw [hapex]
    exact heTedge _
  · convert hGTedge y using 2
    ext m t
    exact congrArg (fun φ : (L ⊗ Δ[1]) ⊗ Δ[1] ⟶ X => φ.app m
      (((L.map (SimplexCategory.const m.unop ⦋0⦌ 0).op) y.1, t),
        (Δ[1] : SSet.{u}).map (SimplexCategory.const m.unop ⦋0⦌ 0).op y.2)) hcone

/-- **Transports of cones exist**, over any path of diagrams made of coCartesian edges. -/
theorem exists_isCoCartesianPath (hp : IsCoCartesianFibration p)
    (d : Δ[1] ⟶ relativeDiagrams p L) (z : (relativeCones p L) _⦋0⦌)
    (hzd : (toDiagrams p L).app _ z = d.app _ (stdSimplex.obj₀Equiv.symm 0))
    (hd : ∀ l : L _⦋0⦌, IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (const l) (𝟙 _) ≫ relativeDiagrams.diagram d))) :
    ∃ c : Δ[1] ⟶ relativeCones p L, c.app _ (stdSimplex.obj₀Equiv.symm 0) = z ∧
      c ≫ toDiagrams p L = d ∧ IsCoCartesianPath c := by
  have := hp.1
  refine exists_isCoCartesianPath_of_lifts d (fun x hx => ?_) z hzd hd
  obtain ⟨e, he, hep, hec⟩ := hp.2 x (SSet.yonedaEquiv (relativeDiagrams.base d)) (by
    rw [hx, ← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply])
  exact ⟨e, he, hec, hep⟩

variable [Quasicategory S] {q : X ⟶ S}

/-- Two paths of cones over one path of diagrams from one cone, all of whose ends are initial
over their diagrams, have coCartesian apexes together. -/
theorem isCoCartesianEdge_apex_of_isInitialOver [InnerFibration q]
    (c c' : Δ[1] ⟶ relativeCones q L)
    (hc₀ : c.app _ (stdSimplex.obj₀Equiv.symm 0) = c'.app _ (stdSimplex.obj₀Equiv.symm 0))
    (hcd : c ≫ toDiagrams q L = c' ≫ toDiagrams q L)
    (hc : IsCoCartesianEdge q (SSet.yonedaEquiv (apex c)))
    (h₀ : IsInitialOver (toDiagrams q L) (c'.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hcol : IsInitialOver (toDiagrams q L) (c.app _ (stdSimplex.obj₀Equiv.symm 1)))
    (h₁ : IsInitialOver (toDiagrams q L) (c'.app _ (stdSimplex.obj₀Equiv.symm 1))) :
    IsCoCartesianEdge q (SSet.yonedaEquiv (apex c')) := by
  have : Quasicategory X := quasicategory_of_innerFibration q
  let π := toDiagrams q L
  let e := SSet.yonedaEquiv c
  let e' := SSet.yonedaEquiv c'
  have he₁ : ∀ a : Δ[1] ⟶ relativeCones q L,
      (relativeCones q L).δ 1 (SSet.yonedaEquiv a) = a.app _ (stdSimplex.obj₀Equiv.symm 0) :=
    fun a => (yonedaEquiv_symm_app_zero _).symm.trans (by rw [Equiv.symm_apply_apply])
  have he₀ : ∀ a : Δ[1] ⟶ relativeCones q L,
      (relativeCones q L).δ 0 (SSet.yonedaEquiv a) = a.app _ (stdSimplex.obj₀Equiv.symm 1) :=
    fun a => (yonedaEquiv_symm_app_one _).symm.trans (by rw [Equiv.symm_apply_apply])
  have hi₀ : IsInitialOver π ((relativeCones q L).δ 1 e) := he₁ c ▸ hc₀ ▸ h₀
  have hi₁ : IsInitialOver π ((relativeCones q L).δ 0 e) := he₀ c ▸ hcol
  have hi₂ : IsInitialOver π ((relativeCones q L).δ 0 e') := he₀ c' ▸ h₁
  let w : (relativeDiagrams q L) _⦋1⦌ := SSet.yonedaEquiv (c' ≫ π)
  have hwe : π.app _ e = w := by rw [← SSet.yonedaEquiv_comp, hcd]
  have hwe' : π.app _ e' = w := by rw [← SSet.yonedaEquiv_comp]
  obtain ⟨T, hT₂, hT₁, hTπ⟩ := IsInitialOver.exists_triangle e e'
    ((he₁ c').trans ((he₁ c).trans hc₀).symm) ((relativeDiagrams q L).σ 1 w)
    ((δ_comp_σ_succ_apply (i := (1 : Fin 2)) w).trans hwe.symm)
    ((δ_comp_σ_self_apply (i := (1 : Fin 2)) w).trans hwe'.symm) hi₀ hi₁ hi₂
  let m := (relativeCones q L).δ 0 T
  have hm₁ : (relativeCones q L).δ 1 m = (relativeCones q L).δ 0 e := by
    rw [← hT₂]
    exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) T).symm
  have hm₀ : (relativeCones q L).δ 0 m = (relativeCones q L).δ 0 e' := by
    rw [← hT₁]
    exact δ_comp_δ_self_apply (i := (0 : Fin 2)) T
  let w₁ := (relativeDiagrams q L).δ 0 w
  have hπm : π.app _ m = (relativeDiagrams q L).σ 0 w₁ := by
    rw [δ_naturality_apply, hTπ]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl w
  -- the inverse of the comparison and its inverse
  have hid : ∀ x, π.app _ x = w₁ → π.app _ ((relativeCones q L).σ 0 x) =
      (relativeDiagrams q L).σ 0 w₁ := fun x hx => by rw [σ_naturality_apply, hx]
  have hstep : ∀ a : (relativeCones q L) _⦋1⦌, π.app _ a = (relativeDiagrams q L).σ 0 w₁ →
      IsInitialOver π ((relativeCones q L).δ 1 a) → IsInitialOver π ((relativeCones q L).δ 0 a) →
      ∃ t : (relativeCones q L) _⦋2⦌, (relativeCones q L).δ 2 t = a ∧
        (relativeCones q L).δ 1 t = (relativeCones q L).σ 0 ((relativeCones q L).δ 1 a) ∧
        π.app _ ((relativeCones q L).δ 0 t) = (relativeDiagrams q L).σ 0 w₁ := fun a ha hsrc htgt => by
    have hx : π.app _ ((relativeCones q L).δ 1 a) = w₁ := by
      rw [δ_naturality_apply, ha]
      exact δ_comp_σ_succ_apply (i := (0 : Fin 1)) w₁
    obtain ⟨t, ht₂, ht₁, htπ⟩ := IsInitialOver.exists_triangle a
      ((relativeCones q L).σ 0 ((relativeCones q L).δ 1 a))
      (δ_comp_σ_succ_apply (i := (0 : Fin 1)) _)
      ((relativeDiagrams q L).σ 0 ((relativeDiagrams q L).σ 0 w₁))
      (((δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
        (congrArg _ (δ_comp_σ_succ_apply (i := (0 : Fin 1)) w₁))).trans ha.symm)
      ((δ_comp_σ_succ_apply (i := (0 : Fin 2)) _).trans (hid _ hx).symm) hsrc htgt ((congrArg (IsInitialOver π) (δ_comp_σ_self_apply (i := (0 : Fin 1)) _)).mpr hsrc)
    refine ⟨t, ht₂, ht₁, ?_⟩
    rw [δ_naturality_apply, htπ]
    exact δ_comp_σ_self_apply (i := (0 : Fin 2)) _
  obtain ⟨t, ht₂, ht₁, htπ⟩ := hstep m hπm (hm₁.symm ▸ hi₁) (hm₀.symm ▸ hi₂)
  have hk₁ : (relativeCones q L).δ 1 ((relativeCones q L).δ 0 t) = (relativeCones q L).δ 0 m := by
    rw [← ht₂]
    exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) t).symm
  have hk₀ : (relativeCones q L).δ 0 ((relativeCones q L).δ 0 t) = (relativeCones q L).δ 1 m := by
    refine (δ_comp_δ_self_apply (i := (0 : Fin 2)) t).trans ?_
    exact (congrArg _ ht₁).trans (δ_comp_σ_self_apply (i := (0 : Fin 1)) _)
  obtain ⟨t', ht'₂, ht'₁, -⟩ := hstep _ htπ (hk₁.symm ▸ hm₀.symm ▸ hi₂) (hk₀.symm ▸ hm₁.symm ▸ hi₁)
  let A := (pullback.snd _ _ : relativeCones q L ⟶ X)
  let g : Edge ((relativeCones q L).δ 0 m) ((relativeCones q L).δ 1 m) :=
    Edge.mk ((relativeCones q L).δ 0 t) hk₁ hk₀
  let s : Edge.CompStruct (Edge.mk' m) g (Edge.id _) :=
    Edge.CompStruct.mk t ht₂ rfl (ht₁.trans (Edge.id_edge _).symm)
  let k : Edge ((relativeCones q L).δ 1 m) ((relativeCones q L).δ 0 m) :=
    Edge.mk ((relativeCones q L).δ 0 t')
      (((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) t').symm.trans
        (congrArg _ ht'₂)).trans hk₀)
      (((δ_comp_δ_self_apply (i := (0 : Fin 2)) t').trans (congrArg _ ht'₁)).trans
        ((δ_comp_σ_self_apply (i := (0 : Fin 1)) _).trans hk₁))
  let s' : Edge.CompStruct g k (Edge.id _) :=
    Edge.CompStruct.mk t' ht'₂ rfl (ht'₁.trans ((congrArg _ hk₁).trans (Edge.id_edge _).symm))
  have hinv : Nonempty (Edge.mk' (A.app _ m)).InvStruct := by
    have hg := (SSet.isInvertibleEdge_iff_isIso_homMk (g.map A)).1
      (SSet.isInvertibleEdge_of_left_right (g.map A)
        ((s'.map A).ofEq rfl rfl (congrArg Edge.edge (Edge.map_id _ _)))
        ((s.map A).ofEq rfl rfl (congrArg Edge.edge (Edge.map_id _ _))))
    have hs := (Truncated.HomotopyCategory.homMk_comp_homMk
      ((s.map A).ofEq rfl rfl (congrArg Edge.edge (Edge.map_id _ _))).toTruncated).trans
        (Truncated.HomotopyCategory.homMk_id _)
    obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk ((Edge.mk' m).map A)
      (IsIso.of_isIso_fac_right hs)
    exact ⟨I.ofEq rfl⟩
  have hcomp := IsCoCartesianEdge.long_of_triangle ‹InnerFibration q› (A.app _ T)
    (by
      rw [← δ_naturality_apply, hT₂, ← SSet.yonedaEquiv_comp]
      exact hc)
    (by
      rw [← δ_naturality_apply]
      exact isCoCartesianEdge_of_invStruct q hinv)
  rwa [← δ_naturality_apply, hT₁, ← SSet.yonedaEquiv_comp] at hcomp

/-- **Colimits of coCartesian edges are coCartesian**, for cones in a class of colimit cocones in
fibres that is closed under transport. -/
theorem isCoCartesianEdge_apex (hq : IsCoCartesianFibration q)
    {G : Set ((relativeCones q L) _⦋0⦌)} (hG : ∀ z ∈ G, IsColimitInFibre z)
    (hT : ∀ c : Δ[1] ⟶ relativeCones q L, IsCoCartesianPath c →
      c.app _ (stdSimplex.obj₀Equiv.symm 0) ∈ G → c.app _ (stdSimplex.obj₀Equiv.symm 1) ∈ G)
    (c' : Δ[1] ⟶ relativeCones q L)
    (h₀ : c'.app _ (stdSimplex.obj₀Equiv.symm 0) ∈ G)
    (h₁ : c'.app _ (stdSimplex.obj₀Equiv.symm 1) ∈ G)
    (hd : ∀ l : L _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (const l) (𝟙 _) ≫ relativeDiagrams.diagram (c' ≫ toDiagrams q L)))) :
    IsCoCartesianEdge q (SSet.yonedaEquiv (apex c')) := by
  have := hq.1
  have hinit : ∀ z ∈ G, IsInitialOver (toDiagrams q L) z := fun z hz =>
    isInitialOver_toDiagrams hq z fun a ha hpath => hG _ (hT a hpath (ha ▸ hz))
  obtain ⟨c, hc₀, hcd, hc⟩ := exists_isCoCartesianPath hq (c' ≫ toDiagrams q L)
    (c'.app _ (stdSimplex.obj₀Equiv.symm 0)) rfl hd
  exact isCoCartesianEdge_apex_of_isInitialOver c c' hc₀ hcd hc.1 (hinit _ h₀)
    (hinit _ (hT c hc (hc₀ ▸ h₀))) (hinit _ h₁)

end relativeCones

end InfinityCat
